# SPDX-License-Identifier: Apache-2.0
"""Turn a function on numbers, with any number of loops, into questions about values for a proof by hand.

The code is cut at word 0 and at the first word of every loop. `FromN v x0 x1 …` says: a call that stands at word N with
these registers returns v. Each way from a cut to the next one, or to the return, gives a theorem `wayK` that goes
backwards along it. The author proves `From0` for the model, mostly by induction, and needs no word about the machine.
Nothing here is trusted: acceptance states the claim itself, and these are theorems like any other.
"""
import re
from textwrap import indent

from . import scalar_value
from .compose import Block, Gap, Program, check_rows, step_at
from .loop_paths import Path, Segment
from .scalar import Entry, reduce, rewrites
from .scalar_flow import _bit
from .typed_spec import preserve_from

LIMIT = 64  # ways between the cuts
LONGEST = 4000  # characters of one value
SHOWN = 6000  # characters of Lean's errors in the message


def heads(rows):
    """The words that a jump back leads to, seen from word 0."""
    found, active, done, stack = {0}, set(), set(), [(0, False)]
    while stack:
        i, leave = stack.pop()
        if leave:
            active.discard(i)
            done.add(i)
        elif i in active:
            found.add(i)
        elif i not in done:
            active.add(i)
            stack.append((i, True))
            if rows[i].tag != "ret":
                stack.extend((j, False) for j in rows[i].targets if j not in done)
    return sorted(found)


def ways(rows, cuts):
    found = []
    for start in cuts:
        todo = [(start, (), ())]
        while todo:
            i, words, edges = todo.pop()
            if words and i in cuts:
                found.append(Segment("block", words, edges, i))
            elif rows[i].tag == "ret":
                found.append(Path("straight", (*words, i), edges))
            else:
                for target in reversed(tuple(dict.fromkeys(rows[i].targets))):
                    todo.append((target, (*words, i), edges if rows[i].flow == "next" else (*edges, (i, target))))
            if len(found) + len(todo) > LIMIT:
                raise Gap(start, rows[start].tag, "control", f"more than {LIMIT} ways lead through the code between two loops. "
                                "That is too many")
    return tuple(found)


def plan(rows):
    rows = tuple(rows)
    check_rows(rows)
    for i, row in enumerate(rows):
        # Only what is known goes on. BL, BLR and BR all leave the function here.
        if row.flow not in ("next", "branch", "jump") and row.tag != "ret":
            raise Gap(i, row.tag, "control", "a proof by hand is possible only for a function without calls")
        if any(not 0 <= j < len(rows) for j in row.targets):
            raise Gap(i, row.tag, "control", "target outside the function")
    paths = ways(rows, heads(rows))
    reached = sorted({i for p in paths for i in p.words})
    steps = {i: step_at(i, rows[i], [p for p in paths if i in p.words]) for i in reached}
    for i, step in steps.items():
        if step.access:
            raise Gap(i, step.tag, "memory", "a proof by hand is possible only for a function that touches no data")
    blocks = tuple(Block(i, (i,), (steps[i],), rows[i].targets) for i in reached)
    return Program(rows, None, blocks, paths, {}, frozenset().union(*(s.writes for s in steps.values())),
                   tuple(i for i in reached if rows[i].tag == "ret"), None)


class Hand:
    def __init__(self, fn, interface, program):
        self.fn, self.abi, self.program, self.rows = fn, interface, program, program.rows
        self.keep = preserve_from(self.rows)
        self.steps = {s.word: s for b in program.blocks for s in b.steps}
        self.cuts = sorted({p.words[0] for p in program.paths})
        self.heads = []
        self._live()
        if unknown := self.live[0] - set(interface.inputs):
            i = next(p.words[0] for p in program.paths)
            raise Gap(i, self.rows[i].tag, "input", f"the function reads x{min(unknown)}, but the certify line has no argument there")

    def _live(self):
        """Registers that are read behind a cut before they are written."""
        self.live = {c: frozenset() for c in self.cuts}
        while True:
            new = {c: frozenset() for c in self.cuts}
            for p in self.program.paths:
                live = set(self.live[p.stop]) if isinstance(p, Segment) else {self.abi.result}
                for i in reversed(p.words[:p.before_ret]):
                    live = live - self.steps[i].writes | self.steps[i].reads
                new[p.words[0]] |= live
            new = {c: r - {31} for c, r in new.items()}
            if new == self.live:
                return
            self.live = new

    def at(self, cut, v, values):
        return f"From{cut} img {v} " + " ".join(values[r] for r in sorted(self.live[cut]))

    def definition(self, cut):
        regs = sorted(self.live[cut])
        names = " ".join(["v", *(f"x{r}" for r in regs)])
        known = "".join(f" → t.g[{r}] = x{r}" for r in regs)
        return f"""/-- A call that stands at word {cut} with these registers returns `v`. -/
def From{cut} (img : Image) ({names} : BitVec 64) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s u : State) (t : StateSnap), Loaded img plan E → E.Safe → CodeDet E.code →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → At E (site img {cut}) u → atSnap s t u →
    t.sp = s.regs.SP_EL0 → t.V = (initial s).V → Same s t.g{known} → Ended plan E (fun _ => False) s u v
"""

    def _reduce(self, index):
        """What one way does to the registers, and the conditions of its branches."""
        path = self.program.paths[index]
        words = path.words[:path.before_ret]
        if not words:
            raise Gap(path.words[0], "ret", "control", "nothing stands before the return here, so there is nothing to prove by hand. "
                      "Run the tool without --by-hand")
        cut = path.words[0]
        regs = sorted(self.live[cut])
        edges, when = dict(path.edges), []

        def decision(i, word, row, values, nzcv, held, snap, g, read):
            taken = edges[word] == row.targets[0]

            def chosen(prop):
                if taken:
                    return f"(decide_eq_true when{word})"
                return f"(decide_eq_false {f'(not_not_intro when{word})' if '=' in opposite(prop) and '≠' in prop and '¬' not in opposite(prop) else f'when{word}'})"

            if row.tag == "condBranch":
                if nzcv is None:
                    raise Gap(word, row.tag, "model", "a branch uses a condition that was set before the loop or in an earlier round. "
                              "A proof by hand cannot do that yet")
                cond, p = row.fields[-1], nzcv.word
                prop, proof = nzcv.compared.condition(cond)
                have = (f"have guard{word} : ∃ fl, {snap}.fl = some fl ∧ condHolds {cond} fl = {str(taken).lower()} := by",
                        f"  have ready : condHolds {cond}#4 f{p} = decide ({prop}) := {proof}")
                body = ([f"  exact ⟨f{p}, {held}, ready.trans {chosen(prop)}⟩"] if held else
                        [f"  refine ⟨({snap}.fl.getD 0#4), rfl, ?_⟩", f"  have incoming : ({snap}.fl.getD 0#4) = f{p} := flags{p}",
                         "  rw [incoming]", f"  exact ready.trans {chosen(prop)}"])
                lines = [*have, *body]
            else:
                reg = row.fields[-1]
                if reg not in values:
                    raise Gap(word, row.tag, "model", f"undeclared operands [{reg}]")
                if row.tag in ("cbz", "cbnz"):
                    sf = row.fields[0]
                    prop = f"{scalar_value._read(values, reg, sf)} {'=' if row.tag == 'cbz' else '≠'} 0#{64 if sf else 32}"
                    test = f"cbzIsZero {sf}#1 {reg} {g}"
                    proof = f"CompareValue.{row.tag}{'X' if sf else 'W'} _ {reg} (by decide) operand"
                else:
                    b5, b40 = row.fields[:2]
                    prop, name = _bit(row, values, False)
                    test = f"tbzIsZero {b5}#1 {b40}#5 {reg} {g}"
                    proof = f"BranchValue.{name} _ {reg} (by decide) operand {b40} (by decide)"
                if row.tag in ("cbnz", "tbnz"):
                    test = f"(!{test})"
                lines = [f"have guard{word} : {test} = {str(taken).lower()} := by",
                         f"  have operand : {g}[{reg}] = {values[reg]} := {read(reg)}",
                         f"  exact ({proof}).trans {chosen(prop)}"]
            when.append((word, prop if taken else opposite(prop)))
            return lines

        entry = Entry({r: f"x{r}" for r in regs}, {r: f"h{r}" for r in regs}, "t", "t.g", None, True)
        return reduce(self.program, index, words, entry, decisions=decision, plain=plain), when, entry

    def way(self, index):
        path = self.program.paths[index]
        words, cut = path.words[:path.before_ret], path.words[0]
        done, when, entry = self._reduce(index)
        regs = sorted(self.live[cut])
        texts = {}
        for name, _, shown in done.model:
            texts[name] = replace(shown, texts)
            if len(texts[name]) > LONGEST:
                raise Gap(cut, self.rows[cut].tag, "model", "the tool cannot write out one of the values that the code computes here, because it is "
                          "too long. So a proof by hand is not possible for this function.")
        after = {r: replace(x, texts, True) for r, x in done.values.items()}
        n = len(words)
        out = f"(path{index}.out img t)"
        # The arguments of the recorded steps: the proofs from above, and flags that the way sets itself.
        given = " ".join("rfl" if x.startswith("flags") else x for x in self.program.arguments(path))
        # The way leaves the stack pointer and the memory alone. With `rfl` Lean compares the whole states, all registers too, and
        # that takes twice as long with each instruction or worse. So the states are opened first.
        open_ = f"dsimp only [{', '.join([f'path{index}.out', *(f'path{index}.after{w}' for w in reversed(words))])}]"
        proof = [*done.proof, f"have kept' : Same s {out}.g := fun j hj hi =>",
                 f"  (by simp (disch := omega) only [{rewrites(n)}] : {done.g}[j] = t.g[j]).trans (kept j hj hi)",
                 f"obtain ⟨u',run,here',snap',log⟩ := path{index}.body l good det s (fun _ => False) t "
                 f"{given} u here snap",
                 f"have sp' : {out}.sp = s.regs.SP_EL0 := by {open_}; exact sp",
                 f"have mem' : {out}.V = (initial s).V := by {open_}; exact mem"]
        # From here on the state after the way is only a name. Otherwise Lean computes all its registers again at each use.
        hide = f"generalize {out} = last at snap' sp' mem' kept' "

        def answer(reg):
            return f"(show {done.g}[{reg}] = {done.values[reg]} from {done.read(reg, entry.rules, n)})"

        for r in sorted(self.live[path.stop] if isinstance(path, Segment) else {self.abi.result}):
            if r not in after:
                raise Gap(path.words[-1], self.rows[path.words[-1]].tag, "model", f"the tool does not know the value of x{r} at the end of this way. "
                          "This is a fault of the tool. Report it to the tool owner")
        if isinstance(path, Segment):
            premise = f"(next : {self.at(path.stop, 'v', after)})"
            left = sorted(self.live[path.stop])
            proof += [f"have left{r} : {out}.g[{r}] = {done.values[r]} := {answer(r)}" for r in left]
            proof.append(hide + " ".join(f"left{r}" for r in left))
            proof.append("obtain ⟨m,dst,run',log',rest⟩ := next plan E s u' last l good det low lr here' snap' sp' mem' kept' "
                         + " ".join(f"left{r}" for r in left))
            proof.append("exact ⟨_, dst, run.append run', log.append log', rest⟩")
            tells = f"on to word {path.stop}"
        else:
            r = self.abi.result
            premise = f"(result : {after[r]} = v)"
            proof += [f"have value : {out}.g[{r}].toNat = v.toNat :=",
                      f"  congrArg BitVec.toNat ({answer(r)}.trans result)",
                      hide + "value",
                      f"exact ⟨_, Finish.atRet (i := {path.words[-1]}) (out := last) l good det (by decide +kernel) run here' "
                      "snap' log low lr",
                      # Flags of this way may still be set at the return. The claim says nothing about them.
                      "  (kept' 30 (by decide) (by decide)) (fun dst h => ⟨_, by rw [← sp', ← mem']; "
                      "exact ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept', value⟩) rfl⟩"]
            tells = "to the return"
        names = " ".join(["v", *(f"x{r}" for r in regs)])
        conditions = "".join(f"\n    (when{w} : {replace(p, texts)})" for w, p in when)
        head = (f"theorem way{index} {{img : Image}} {{{names} : BitVec 64}}{conditions}\n"
                f"    {premise} : {self.at(cut, 'v', {r: f'x{r}' for r in regs})}")
        self.heads.append(head)
        return f"""/-- From word {cut} {tells}, through {len(words)} instructions. -/
{head} := by
  intro plan E s u t l good det low lr here snap sp mem kept {' '.join(f'h{r}' for r in regs)}
{indent(chr(10).join(proof), '  ')}
"""

    def emit(self):
        a = self.abi
        shape = f"{list(a.inputs)}, {a.result}, 0" if a.extra_inputs else f"{a.input}, none, {a.result}, 0"
        args = a.model_args(f"s.regs.gpr[{r}]" for r in a.inputs)
        low = given(a, (f"x{r}" for r in a.inputs))
        narrow = [f"BitVec.setWidth_eq_extractLsb' (x := s.regs.gpr[{r}]) (by decide : {bits} ≤ 64)"
                  for r, bits in zip(a.inputs, a.input_bits, strict=True) if bits != 64]
        asked = f"have hand := hand {' '.join(f's.regs.gpr[{r}]' for r in a.inputs)}\n  " + (
            f"rw [{', '.join(narrow)}] at hand\n  " if narrow else "")
        names = " ".join(f"x{r}" for r in a.inputs)
        start = self.at(0, f"(f {low})", {r: f"x{r}" for r in a.inputs})
        gives = " ".join("rfl" for _ in self.live[0])
        return f"""def abi : {a.shape} := ⟨{shape}⟩

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {self.keep} ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (y : Nat) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[{a.result}].toNat = y

/-- The run from `u` ends at the return address with `v`. -/
def Ended (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (s u : State) (v : BitVec 64) : Prop :=
  ∃ n dst, Run E n u dst ∧ Recorded plan E P n u dst ∧ dst.regs._PC = E.ret ∧ Done s v.toNat dst

{chr(10).join(self.definition(c) for c in self.cuts)}
{chr(10).join(self.way(i) for i in range(len(self.program.paths)))}
def Spec (img : Image) (shape : {a.shape}) (f : {a.scalar_type}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ n dst, Run E n s dst ∧ Recorded plan E (fun _ => False) n s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f {args}).toNat dst

theorem prove (img : Image) (shape : {a.shape}) (f : {a.scalar_type})
    (fit : shape = abi) (hand : ∀ {names} : BitVec 64, {start}) : Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s l good det here low lr
  {asked}exact hand plan E s s (initial s) l good det low lr here (startSnap s) rfl rfl
    (fun _ _ _ => rfl) {gives}
"""


def given(abi, names):
    """What the model gets of whole registers, written like the W registers in the ways."""
    return " ".join(x if bits == 64 else f"(BitVec.setWidth {bits} {x})" for x, bits in zip(names, abi.input_bits, strict=True))


def plain(row, values):
    """A product or a constant without the words of the machine model, and the proof that it is the same value."""
    tag, f = row.tag, row.fields
    if tag == "orrImm" and f[4] == 31:
        return f"{scalar_value.mask_value(*f[:4])}#64", "by decide +kernel"
    if tag not in ("madd", "msub", "umaddl", "smaddl", "umulh", "smulh"):
        return None
    if tag in ("umulh", "smulh"):
        grow = "BitVec.setWidth" if tag == "umulh" else "BitVec.signExtend"
        x, m = (scalar_value._read(values, r, 1) for r in (f[-2], f[0]))
        return f"BitVec.setWidth 64 (({grow} 128 {x} * {grow} 128 {m}) >>> (64 : Nat))", f"DivideValue.{tag} {x} {m}"
    long = tag in ("umaddl", "smaddl")
    x, m = (scalar_value._read(values, r, 0 if long else f[0]) for r in (f[-2], f[-4]))
    a = scalar_value._read(values, f[-3], 1 if long else f[0])
    op = "-" if tag == "msub" else "+"
    if long:
        grow = "BitVec.setWidth" if tag == "umaddl" else "BitVec.signExtend"
        text, proof = f"{grow} 64 {x} * {grow} 64 {m}", f"DivideValue.{tag} {a} {x} {m}"
    else:
        text = f"{x} * {m}"
        proof = (f"DivideValue.{tag}32 {a} {x} {m}" if not f[0] else f"DivideValue.msub64 {a} {x} {m}" if tag == "msub" else
                 f"(DivideValue.umaddl {a} {x} {m}).trans (by rw [BitVec.setWidth_eq, BitVec.setWidth_eq])")
    if f[-3] == 31 and op == "+":
        proof = f"({proof}).trans (" + ("BitVec.zero_add _)" if long or f[0] else "congrArg (BitVec.setWidth 64) (BitVec.zero_add _))")
    else:
        text = f"{a} {op} {text}"
    return text if long or f[0] else f"BitVec.setWidth 64 ({text})", proof


def _single(text):
    """A word, a number, or a text in one pair of brackets."""
    if re.fullmatch(r"\w+|\d+#\d+", text):
        return True
    depth = 0
    for i, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        if not depth:
            return text[0] == "(" and i == len(text) - 1
    return False


def replace(text, texts, atom=False):
    """Write the values in full, in brackets where they are not a single word."""
    def full(m):
        value = texts.get(m[0], m[0])
        inside = text[m.start() - 1:m.start()] == "(" and text[m.end():m.end() + 1] == ")"
        return value if _single(value) or inside or m[0] == text else f"({value})"
    out = re.sub(r"\bv\d+\b", full, text)
    return f"({out})" if atom and not _single(out) else out


def opposite(prop):
    m = re.fullmatch(r"([^=≠∧∨¬<≤>≥→↔]+) ([=≠]) ([^=≠∧∨¬<≤>≥→↔]+)", prop)
    if not m or any(side.count("(") != side.count(")") for side in (m[1], m[3])):
        return f"¬({prop})"
    return f"{m[1]} {'≠' if m[2] == '=' else '='} {m[3]}"


def emit(fn, interface, program):
    return Hand(fn, interface, program).emit()


def questions(elf, source, model):
    """What the author has to prove, for a file without a proof."""
    from . import linked, typed_spec
    layout, declared = typed_spec.interfaces(source, strict=True)
    (name, abi), = declared.items()
    fn = linked.load_image(elf, declared)[name]
    hand = Hand(fn, abi, plan(fn.rows))
    for i in range(len(hand.program.paths)):
        hand.way(i)
    # The certify line introduces its own names before the proof starts. They stand for whole registers.
    text = typed_spec._headers(source)
    line = text[re.search(r"^[ \t]*certify\b", text, re.M).start():]
    named = dict(zip(abi.inputs, re.findall(r"\(\s*([^\s:()]+)\s*:", line), strict=False))
    call = f"{model} {given(abi, (named[r] for r in abi.inputs))}"
    full = f"{layout}.{name}"
    start = " ".join(named[r] for r in sorted(hand.live[0]))
    says = "\n".join(f"  {full}.From{c} image v " + " ".join(f"x{r}" for r in sorted(hand.live[c])) for c in hand.cuts)
    ways = "\n\n".join(hand.heads)
    numbers = list(named.values())
    narrow = [(named[r], bits) for r, bits in zip(abi.inputs, abi.input_bits, strict=True) if bits != 64]
    low = ""
    if narrow:
        one, bits = narrow[0]
        whole = (f"{one} is still the whole register. Its upper {64 - bits} bits" if len(narrow) == 1 else
                 "they are still whole registers. Their upper bits")
        low = (f" Your model gets only {' and '.join(f'the low {b} bits of {x}' for x, b in narrow)}. In the questions {whole} can hold "
               "anything, because the caller may leave anything there. So your proof must hold for every value of them.")
    return (f"NO PROOF YET. The certify line of your file has no proof. So this run checked nothing, also not the theorems that are already in your file. Write your own theorems before the certify line, and the end of the proof after "
            f"`models {model} by`. It has to prove\n\n"
            f"  {full}.From0 image ({call}) {start}\n\n"
            f"Here {', '.join(numbers)} {'are' if len(numbers) > 1 else 'is'} given, {'each ' if len(numbers) > 1 else ''}as a whole register with 64 bits.{low}\n\n"
            f"`FromN image v x0 x1 ...` says: a call that stands at instruction N, counted from 0, with these values in the "
            "registers x0, x1 and so on, reaches the return, and the result is v. So a proof also shows that each loop ends. `image` is "
            "the program. You need to know nothing else about it. The tool cuts the program at instruction 0 and at the start of each "
            f"loop:\n\n{says}\n\n"
            "The tool proves the theorems below itself, in each run with your proof. Each goes along one way through the program, to the "
            "next cut or to the return. You use them backwards: to show `From0`, take the way that fits and prove its conditions. "
            "`whenN` is the condition of the branch at instruction N, `result` says what is returned, `next` is what you must show at "
            f"the next cut. Below, `img` is `image`, and the names stand in `{full}`, for example `{full}.way0`:\n\n{ways}\n\n"
            "A loop needs a theorem of yours for its cut, mostly by induction on a number that gets smaller in each round. Give the value "
            "for every start of a round, not only for the first one. To find it, follow the program for a few rounds with an example and "
            "write down what each register holds before each round. If a loop does not end for some input, your claim is false and "
            "has no proof. Do not change the model to get around that. Say so in your answer, and name the input.\n"
            f"Only these tactics are allowed in the proof: {', '.join(f'`{t}`' for t in TACTICS)}. Everything else is refused, for "
            "example `sorry`, `grind`, `bv_decide`, `native_decide` and `conv`. `open`, attributes and all options except `+kernel` are refused too. Mathlib "
            "cannot be imported.")


# The tactics of `proofForms` in accept.lean, as an author writes them. test_hand compares the two lists.
TACTICS = ("intro", "intros", "exact", "refine", "apply", "assumption", "rfl", "eq_refl", "have", "show", "change", "suffices", "obtain",
           "rcases", "rintro", "cases", "induction", "by_cases", "constructor", "left", "right", "exists", "exfalso", "contradiction",
           "subst", "specialize", "generalize", "clear", "revert", "rename", "rename_i", "split", "injection", "congr", "rw", "rewrite", "rwa", "simp",
           "simp_all", "simpa", "dsimp", "unfold", "ext", "funext", "calc", "omega", "bv_omega", "ac_rfl", "decide", "decide +kernel",
           "first", "try", "repeat", "repeat'", "all_goals", "any_goals", "case", "case'", "skip", "done")

UNFINISHED = ("NO PASS. Lean does not accept your proof yet. The reason can be the proof, the model or the program. First compare the model "
              "with the program for a few small inputs. Do not change the model only to make the proof work: it must say what was "
              "asked for. This is what Lean says:")


def without_by(text, headers):
    """A file that ends in a bare `models m by` has no proof yet, like one that ends in `models m`."""
    m = re.search(r"\bmodels\s+[A-Za-z_][A-Za-z_0-9.]*\s+(by)\s*\Z", headers)
    return text[:m.start(1)] + text[m.end(1):] if m else text


def said(errors, whole, text, name):
    """Lean's errors with the line numbers of the author's file."""
    above = whole.count("\n", 0, whole.index(text)) if text in whole else None

    def place(m):
        line = int(m[1]) - (above or 0)
        return f"line {line}, column {int(m[2]) + 1}: " if above is not None and line > 0 else m[0]
    shown = re.sub(r"(?m)^error: \S*Author\.lean:(\d+):(\d+): ", place, errors).strip()
    if len(shown) <= SHOWN:
        return shown
    return shown[:SHOWN].rsplit("\n", 1)[0] + f"\n\nThis is only the first part. All of it is in {name} in the output folder."


NUMBERS = "a proof by hand is possible only for a function that takes numbers, not arrays"


def refuse(interface):
    """A header that this way does not take. Said before anything is generated."""
    if interface.length is not None:
        return NUMBERS
    if interface.frame:
        return "a proof by hand is possible only with frame 0"
    if getattr(interface, "second", None) is not None or interface.result_bits != 64:
        return "a proof by hand is possible only for one result with 64 bits, returns x0"
    return ""


def run(cert, kind, abi, branched=False, stack=None, plan="accessPlan", *, pc=None):
    """The example: the claim holds for a concrete call. Acceptance states the same again and compares."""
    args = abi.model_args(f"start.regs.gpr[{r}]" for r in abi.inputs)
    return f"""namespace {kind}Case

def Result {{model : {abi.scalar_type}}} (_ : Spec image abi model) : Prop :=
  ∃ n dst, Run machine n start dst ∧ Recorded {plan} machine (fun _ => False) n start dst ∧
    dst.regs._PC = machine.ret ∧ Done start (model {args}).toNat dst

theorem concrete_run {{model : {abi.scalar_type}}} (h : Spec image abi model) :
    Result h :=
  h.2 {plan} machine start loadedHere (Platform.Linked.safe checked)
    (Platform.Linked.det checked) entered stopLow rfl

theorem witnessed : Result {cert} := concrete_run {cert}

end {kind}Case
"""


def modules(functions, interfaces, namespace, layout, *, author_module=None, author_namespace=""):
    from . import certification as c, witnesses
    (name, abi), = interfaces.items()
    fn = functions[name]
    program = plan(fn.rows)
    imports = [namespace + ".Gen.Paths", *("CertiFFI.Card.Entry.CallSafety." + n for n in
               ("LoopScalar", "LoopFold", "BranchValue", "CompareValue", "FlagValue", "DivideValue"))]
    out = {"Paths": c._paths(namespace, layout, functions, {name: program}),
           "Image": c.module(imports, c.section(f"{namespace}.{layout}.{name}", emit(fn, abi, program)))}
    if author_module is not None:
        body = witnesses.emit_witnesses(functions, interfaces, namespace, layout, author_namespace=author_namespace, run=run)
        out |= c._witness_modules(namespace, author_module, body)
    return out
