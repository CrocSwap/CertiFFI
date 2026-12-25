# SPDX-License-Identifier: Apache-2.0
"""Turn a function on numbers and read-only structs, with any number of loops, into questions about values for a proof by hand.

The code is cut at word 0 and at the first word of every loop. `FromN v x0 x1 …` says: a call that stands at word N with
these registers returns v. Each way from a cut to the next one, or to the return, gives a theorem `wayK` that goes
backwards along it. With structs, their contents t0, t1, … stand before v, and a register that holds the address of a struct is
not shown: no question speaks of an address. The author proves `From0` for the model, mostly by induction, and needs no word about the machine.
Nothing here is trusted: acceptance states the claim itself, and these are theorems like any other.
"""
import re
from textwrap import indent

from . import scalar_value, struct_flow, struct_spec
from .compose import Block, Gap, Program, check_rows, step_at
from .loop_paths import Path, Segment
from .scalar import Entry, reduce, rewrites
from .scalar_flow import _bit
from .typed_spec import preserve_from, project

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


def plan(rows, structs=False):
    rows = tuple(rows)
    check_rows(rows)
    for i, row in enumerate(rows):
        if row.flow == "call" or (row.flow == "indirect" and row.tag != "ret"):
            raise Gap(i, row.tag, "control", "a proof by hand is possible only for a function without calls")
        if any(not 0 <= j < len(rows) for j in row.targets):
            raise Gap(i, row.tag, "control", "target outside the function")
    paths = ways(rows, heads(rows))
    reached = sorted({i for p in paths for i in p.words})
    steps = {i: step_at(i, rows[i], [p for p in paths if i in p.words]) for i in reached}
    for i, step in steps.items():
        if step.access and not structs:
            raise Gap(i, step.tag, "memory", "a proof by hand is possible only for a function that touches no data, or reads structs of the certify line")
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
        self.structs = interface.structs if isinstance(interface, struct_spec.StructInterface) else ()
        self.case = struct_flow.Case(interface, (True,) * len(self.structs)) if self.structs else None
        self.pointers = {p.reg: k for k, p in enumerate(self.structs)}
        self.inputs = {a.reg: a.bits for a in interface.numbers} if self.structs else dict(
            zip(interface.inputs, interface.input_bits, strict=True))
        self.contents = "".join(f" t{k}" for k in range(len(self.structs)))
        self.scope = f"(scope s{self.contents})" if self.structs else "(fun _ => False)"
        self._live()
        if unknown := self.live[0] - self.inputs.keys() - self.pointers.keys():
            i = next(p.words[0] for p in program.paths)
            raise Gap(i, self.rows[i].tag, "input", f"the function reads x{min(unknown)}, but the certify line has no argument there")
        self._hold()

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

    def _hold(self):
        """For each cut the registers that hold the address of a struct, whichever way leads there."""
        self.held = {0: self.pointers}
        while self.structs:
            new = {0: self.pointers}
            for index, p in enumerate(self.program.paths):
                if isinstance(p, Segment) and p.words[0] in self.held:
                    done, loads, *_ = self._reduce(index)
                    found = {r: loads.pointers[done.values[r]] for r in self.live[p.stop]
                             if done.values.get(r) in loads.pointers}
                    new[p.stop] = dict(new[p.stop].items() & found.items()) if p.stop in new else found
            if new == self.held:
                return
            self.held = new

    def _known(self, cut):
        """The registers with an address, and those with a value."""
        held = {r: self.held.get(cut, {})[r] for r in sorted(self.live[cut] & self.held.get(cut, {}).keys())}
        return held, sorted(self.live[cut] - held.keys())

    def at(self, cut, v, values):
        return f"From{cut} img{self.contents} {v}" + "".join(" " + values[r] for r in self._known(cut)[1])

    def definition(self, cut):
        held, regs = self._known(cut)
        names = " ".join(["v", *(f"x{r}" for r in regs)])
        given = "".join(f" → Claim.BlockGiven struct{k} s t{k}" for k in range(len(self.structs)))
        known = given + "".join(f" → t.g[{r}] = s.regs.gpr[{self.structs[k].reg}]" for r, k in held.items())
        known += "".join(f" → t.g[{r}] = x{r}" for r in regs)
        structs = "".join(f" (t{k} : Contents{k})" for k in range(len(self.structs)))
        return f"""/-- A call that stands at word {cut} with these registers returns `v`. -/
def From{cut} (img : Image){structs} ({names} : BitVec 64) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s u : State) (t : StateSnap), Loaded img plan E → E.Safe → CodeDet E.code →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → At E (site img {cut}) u → atSnap s t u →
    t.sp = s.regs.SP_EL0 → t.V = (initial s).V → Same s t.g{known} → Ended plan E {self.scope} s u v
"""

    def _reduce(self, index):
        """What one way does to the registers, and the conditions of its branches."""
        path = self.program.paths[index]
        words = path.words[:path.before_ret]
        if not words:
            raise Gap(path.words[0], "ret", "control", "nothing stands before the return here, so there is nothing to prove by hand. "
                      "Run the tool without --by-hand")
        cut = path.words[0]
        held_, regs = self._known(cut)
        loads = struct_flow.Loads(self.case, memory="mem") if self.structs else None
        edges, when = dict(path.edges), []

        def plain(word, tag, prop):
            """No question may speak of an address."""
            if loads and (names := loads.named(prop)):
                raise Gap(word, tag, "struct", f"the code compares or tests the address of {' and '.join(names)}. A proof by hand "
                          "cannot do that yet. It can only read fields")
            return prop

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
                plain(word, row.tag, prop)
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
                plain(word, row.tag, prop)
                if row.tag in ("cbnz", "tbnz"):
                    test = f"(!{test})"
                lines = [f"have guard{word} : {test} = {str(taken).lower()} := by",
                         f"  have operand : {g}[{reg}] = {values[reg]} := {read(reg)}",
                         f"  exact ({proof}).trans {chosen(prop)}"]
            when.append((word, prop if taken else opposite(prop)))
            return lines

        values = {r: f"x{r}" for r in regs} | {r: f"(s.regs.gpr[{self.structs[k].reg}])" for r, k in held_.items()}
        entry = Entry(values, {r: f"h{r}" for r in values}, "t", "t.g", None, True)
        return reduce(self.program, index, words, entry, loads, decision), loads, when, entry

    def way(self, index):
        path = self.program.paths[index]
        words, cut = path.words[:path.before_ret], path.words[0]
        done, loads, when, entry = self._reduce(index)
        held, regs = self._known(cut)
        texts = {}
        for name, _, shown in done.model:
            texts[name] = replace(shown, texts)
            if len(texts[name]) > LONGEST:
                raise Gap(cut, self.rows[cut].tag, "model", "one of the values is too long to show, so a proof by hand is not possible")
        after = {r: replace(x, texts, True) for r, x in done.values.items()}
        n = len(words)
        out = f"(path{index}.out img t{''.join(loads.texts) if loads else ''})"
        # The arguments of the recorded steps: what the loads give, the proofs from above, and flags that the way sets itself.
        data = iter(loads.data if loads else ())
        given = " ".join(next(data) if re.fullmatch(r"(?:d|lo|hi)\d+", x) else "rfl" if x.startswith("flags") else x
                         for x in self.program.arguments(path))
        proof = [*done.proof, f"have kept' : Same s {out}.g := fun j hj hi =>",
                 f"  (by simp (disch := omega) only [{rewrites(n)}] : {done.g}[j] = t.g[j]).trans (kept j hj hi)",
                 f"obtain ⟨u',run,here',snap',log⟩ := path{index}.body l good det s {self.scope} t "
                 f"{given} u here snap"]

        def answer(reg):
            return f"(show {done.g}[{reg}] = {done.values[reg]} from {done.read(reg, entry.rules, n)})"

        for r in sorted(self.live[path.stop] if isinstance(path, Segment) else {self.abi.result}):
            if r not in after:
                raise Gap(path.words[-1], self.rows[path.words[-1]].tag, "model", f"x{r} has no known value")
        structs = [f"given{k}" for k in range(len(self.structs))]
        if isinstance(path, Segment):
            there, others = self._known(path.stop)
            for r in others:
                if loads and loads.named(done.values[r]):
                    raise Gap(path.words[-1], self.rows[path.words[-1]].tag, "struct",
                              f"x{r} holds an address on one way to word {path.stop} and something else on another")
            premise = f"(next : {self.at(path.stop, 'v', after)})"
            proof.append(f"obtain ⟨m,dst,run',log',rest⟩ := next plan E s u' _ l good det low lr here' snap' sp mem kept' "
                         + " ".join([*structs, *(answer(r) for r in (*there, *others))]))
            proof.append("exact ⟨_, dst, run.append run', log.append log', rest⟩")
            tells = f"on to word {path.stop}"
        else:
            r = self.abi.result
            if loads and loads.named(done.values[r]):
                raise Gap(path.words[-1], "ret", "struct", "the result is the address of a struct. Models of structs do not see "
                          "addresses, so this is not supported yet")
            premise = f"(result : {after[r]} = v)"
            proof += [f"have value : {out}.g[{r}]{'' if structs else '.toNat'} = v{'' if structs else '.toNat'} :=",
                      f"  {answer(r)}.trans result" if structs else f"  congrArg BitVec.toNat ({answer(r)}.trans result)",
                      f"exact ⟨_, Finish.atRet (i := {path.words[-1]}) (out := {out}) l good det (by decide +kernel) run here' "
                      "snap' log low lr",
                      "  (kept' 30 (by decide) (by decide)) (fun dst h => ⟨_, by rw [← sp, ← mem]; exact h, kept', value⟩) rfl⟩"]
            tells = "to the return"
        names = " ".join(["v", *(f"x{r}" for r in regs)])
        contents = "".join(f" {{t{k} : Contents{k}}}" for k in range(len(self.structs)))
        conditions = "".join(f"\n    (when{w} : {replace(p, texts)})" for w, p in when)
        head = (f"theorem way{index} {{img : Image}}{contents} {{{names} : BitVec 64}}{conditions}\n"
                f"    {premise} : {self.at(cut, 'v', {r: f'x{r}' for r in regs})}")
        self.heads.append(head)
        return f"""/-- From word {cut} {tells}, through {len(words)} instructions. -/
{head} := by
  intro plan E s u t l good det low lr here snap sp mem kept {' '.join([*structs, *(f'h{r}' for r in (*held, *regs))])}
{indent(chr(10).join(proof), '  ')}
"""

    def emit(self):
        a = self.abi
        places = ["xs" + ".2" * k + ".1" for k in range(len(self.structs))]

        def call(contents, register):
            """The model's arguments."""
            if not self.structs:
                return a.model_args(register(r) for r in self.inputs)
            return " ".join([*contents, *(project(register(r), bits) for r, bits in self.inputs.items())])

        def gpr(r):
            return f"s.regs.gpr[{r}]"

        if self.structs:
            shape, model = a.shape, a.model_type
            top = f"def abi : {shape} := {a.lean_abi}\n\n{struct_flow.shapes(a)}\n\n{self.case.scope}"
            answer, final = f"acc : BitVec {a.result_bits}", f"g[{a.result}] = acc"
            xs, given, scope = " (xs : Claim.Ins blocks)", " Claim.All s blocks xs →", "(Claim.InAreas (Claim.areas s blocks xs))"
        else:
            shape, model = a.shape, a.scalar_type
            fields = f"{list(a.inputs)}, {a.result}, 0" if a.extra_inputs else f"{a.input}, none, {a.result}, 0"
            top = f"def abi : {shape} := ⟨{fields}⟩\n"
            answer, final = "y : Nat", f"g[{a.result}].toNat = y"
            xs, given, scope = "", "", self.scope
        exact = "" if self.structs else ".toNat"
        _, regs = self._known(0)
        contents = [f"t{k}" for k in range(len(self.structs))]
        start = self.at(0, f"(f {call(contents, 'x{}'.format)})", {r: f"x{r}" for r in regs})
        binders = "".join(f" (t{k} : Contents{k})" for k in range(len(self.structs)))
        binders += f" ({' '.join(f'x{r}' for r in self.inputs)} : BitVec 64)" if self.inputs else ""
        facts = [f"given.{'2.' * k}1" for k in range(len(self.structs))] + ["rfl"] * len(self.live[0])
        return f"""{top}
def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {self.keep} ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) ({answer}) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ {final}

/-- The run from `u` ends at the return address with `v`. -/
def Ended (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (s u : State) (v : BitVec 64) : Prop :=
  ∃ n dst, Run E n u dst ∧ Recorded plan E P n u dst ∧ dst.regs._PC = E.ret ∧ Done s v{exact} dst

{chr(10).join(self.definition(c) for c in self.cuts)}
{chr(10).join(self.way(i) for i in range(len(self.program.paths)))}
def Spec (img : Image) (shape : {shape}) (f : {model}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State){xs},
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →{given}
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ n dst, Run E n s dst ∧ Recorded plan E {scope} n s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f {call(places, gpr)}){exact} dst

theorem prove (img : Image) (shape : {shape}) (f : {model})
    (fit : shape = abi) (hand : ∀{binders}, {start}) : Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s{' xs' if self.structs else ''} l good det here{' given' if self.structs else ''} low lr
  exact hand {' '.join([*places, *map(gpr, self.inputs)])} plan E s s (initial s) l good det low lr here (startSnap s) rfl rfl
    (fun _ _ _ => rfl) {' '.join(facts)}
"""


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
    m = re.fullmatch(r"([^=≠∧∨]+) ([=≠]) (0#\d+)", prop)
    return f"{m[1]} {'≠' if m[2] == '=' else '='} {m[3]}" if m else f"¬({prop})"


def emit(fn, interface, program):
    return Hand(fn, interface, program).emit()


def interfaces(source):
    if struct_spec.declared(source):
        return struct_spec.interfaces(source)
    from . import typed_spec
    return typed_spec.interfaces(source, strict=True)


def questions(elf, source, model):
    """What the author has to prove, for a file without a proof."""
    from . import linked, typed_spec
    layout, declared = interfaces(source)
    (name, abi), = declared.items()
    fn = linked.load_image(elf, declared)[name]
    structs = getattr(abi, "structs", ())
    hand = Hand(fn, abi, plan(fn.rows, bool(structs)))
    for i in range(len(hand.program.paths)):
        hand.way(i)
    # The certify line introduces its own names before the proof starts. A number stands for a whole register.
    if structs:
        given = {n.reg: n.name for n in abi.numbers}
        call = " ".join([model, *(p.name for p in structs), *(project(n.name, n.bits) for n in abi.numbers)])
    else:
        text = typed_spec._headers(source)
        line = text[re.search(r"^[ \t]*certify\b", text, re.M).start():]
        given = dict(zip(abi.inputs, re.findall(r"\(\s*([^\s:()]+)\s*:", line), strict=False))
        call = f"{model} {abi.model_args(given[r] for r in abi.inputs)}"

    def named(text):
        """The names of the certify line and of its fields for the contents."""
        def field(m):
            p = structs[int(m[1])]
            f = p.struct.fields[m[2].count("2")]
            return f"{p.name}.{f.name}" + ("" if f.count == 1 else m[3])
        text = re.sub(r"\(?\bt(\d+)((?:\.2)*)\.1(\[\d+\])\)?", lambda m: field(m) if m[0][0] == "(" and m[0][-1] == ")" else
                      ("(" if m[0][0] == "(" else "") + field(m) + (")" if m[0][-1] == ")" else ""), text)
        text = re.sub(r"\bContents(\d+)\b", lambda m: structs[int(m[1])].struct.name, text)
        return re.sub(r"\bt(\d+)\b", lambda m: structs[int(m[1])].name, text) if structs else text

    full = f"{layout}.{name}"
    contents = "".join(f" {p.name}" for p in structs)
    start = "".join(" " + given[r] for r in hand._known(0)[1])
    says = "\n".join(f"  {full}.From{c} image{contents} v" + "".join(f" x{r}" for r in hand._known(c)[1]) for c in hand.cuts)
    ways = "\n\n".join(named(x) for x in hand.heads)
    numbers = list(given.values())
    whole = (f"Here {', '.join(numbers)} {'are' if len(numbers) > 1 else 'is'} given, each as a whole register with 64 bits.\n\n"
             if numbers else "")
    fields = (f"{' and '.join(p.name for p in structs)} {'stand' if len(structs) > 1 else 'stands'} for what the "
              "struct holds. This does not change during the call. No address occurs in the questions.\n\n" if structs else "")
    return (f"NO PROOF YET. Your file has no proof. Write your own theorems before the certify line, and the end of the proof after "
            f"`models {model} by`. It has to prove\n\n"
            f"  {full}.From0 image{contents} ({call}){start}\n\n{whole}{fields}"
            f"`FromN image{contents} v x0 x1 ...` says: a call that stands at instruction N, counted from 0, with these values in the "
            "registers x0, x1 and so on, reaches the return, and the result is v. So a proof also shows that each loop ends. `image` is "
            "the program. You need to know nothing else about it. The tool cuts the program at instruction 0 and at the start of each "
            f"loop:\n\n{says}\n\n"
            "The tool proves the theorems below itself, in each run with your proof. Each goes along one way through the program, to the "
            "next cut or to the return. You use them backwards: to show `From0`, take the way that fits and prove its conditions. "
            "`whenN` is the condition of the branch at instruction N, `result` says what is returned, `next` is what you must show at "
            f"the next cut. Below, `img` is `image`, and the names stand in `{full}`, for example `{full}.way0`:\n\n{ways}\n\n"
            "A loop needs a theorem of yours for its cut, mostly by induction on a number that gets smaller in each round. Give the value "
            "for every start of a round, not only for the first one. To find it, follow the program for a few rounds with an example and "
            "write down what each register holds before each round.\n"
            "Not allowed in the proof, among others: `sorry`, `grind`, `bv_decide`, `native_decide`, `conv`, `open`, attributes and "
            "options. `simp`, `omega`, `rw`, `induction` and `decide +kernel` are allowed. Mathlib is not there.")


UNFINISHED = ("NO PASS. Lean does not accept your proof yet. The reason can be the proof, the model or the program. First compare the model "
              "with the program for a few small inputs. Do not change the model only to make the proof work: it must say what was "
              "asked for. This is what Lean says:")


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


def refuse(interface):
    """A header that this way does not take. Said before anything is generated."""
    if interface.length is not None:
        return "a proof by hand is possible only for a function that takes numbers or read-only structs, not arrays"
    if interface.frame:
        return "a proof by hand is possible only with frame 0"
    if any(p.null for p in getattr(interface, "structs", ())):
        return "a proof by hand is not possible yet for a struct with `or null`"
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
    structs = isinstance(abi, struct_spec.StructInterface)
    program = plan(fn.rows, structs)
    # With structs the same modules as in certification._generate_struct, and the claim of a loop.
    imports = [namespace + ".Gen.Paths", *("CertiFFI.Card.Entry.CallSafety." + n for n in
               (("LoopScalar", "LoopFold", "BranchValue", "CompareValue", "StoreMapValue", "StructCertify", "StructRead", "StructLoop")
                if structs else ("LoopScalar", "LoopFold", "BranchValue", "CompareValue", "FlagValue")))]
    out = {"Paths": c._paths(namespace, layout, functions, {name: program}),
           "Image": c.module(imports, c.section(f"{namespace}.{layout}.{name}", emit(fn, abi, program)))}
    if author_module is not None and structs:
        from . import struct_witnesses
        body = struct_witnesses.emit(fn, abi, namespace, layout, author_namespace=author_namespace, counted=False)
        out |= c._witness_modules(namespace, author_module, body, platform="PlatformStruct")
    elif author_module is not None:
        body = witnesses.emit_witnesses(functions, interfaces, namespace, layout, author_namespace=author_namespace, run=run)
        out |= c._witness_modules(namespace, author_module, body)
    return out
