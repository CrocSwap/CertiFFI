# SPDX-License-Identifier: Apache-2.0
"""Values, step counts and proofs for scalar functions with branches but no loop.

A block states two functions of the registers that are read later: valueN is what the
function returns from word N on, stepsN how many instructions that takes. Its theorem
blockN is proved once, from the theorems of its successors.

Where the two sides of a branch meet again, each register that differs becomes one `if`:

    let y0 : BitVec 64 := if x < 5#64 then 5#64 else x
    …

so ifs in a row add up instead of multiplying. Sides that return early stay nested.
"""
from dataclasses import dataclass
import re
from textwrap import indent

from .compare_value import SELECTS
from .compose import Gap
from . import flag_value, scalar_blocks, scalar_value
from .scalar import Entry, definition, reduce, rewrites, shorten, _live, _names
from .terminal import emit_exit
from .typed_spec import BranchCost, exact_scalar, preserve_from, project

# Longest value shown to the author, in characters, and most registers joined at once.
LIMIT = 20000
JOINED = 4

# Every instruction looks back at all writes before it, so a block costs the square of its length.
BUDGET = 5000
# In a function that reads structs every step also carries the loaded fields. Six instructions before the return already
# needed more than 2000000, ten more than 10000000. It is only a limit: a proof that needs less is not slower.
STRUCT_BUDGET = 2000000


def budget(length, structs=False):
    """Proof budget of a block, if it needs more than the 2000000 heartbeats of the file."""
    need = max(BUDGET * length * length, STRUCT_BUDGET * length if structs else 0)
    return f"set_option maxHeartbeats {need} in\n" if need > 2000000 else ""


def cases(rows):
    """How many combinations of decisions the values distinguish, branches and selects alike."""
    if not scalar_blocks.branched(rows):
        return 1 << sum(row.tag in SELECTS for row in rows)
    count = {}
    for node in reversed(scalar_blocks.order(rows)):
        ways = sum(count[j] for j in node.successors) or 1
        count[node.start] = ways << sum(rows[i].tag in SELECTS for i in node.body)
    return count[0]


class _Long(Exception):
    pass


def _bit(row, values, narrow):
    """The condition under which TBZ or TBNZ branches, and the lemma that reads it from the register."""
    b5, b40, _, reg = row.fields
    k = 32 * b5 + b40
    # A W register is only visible as such in a function on narrow values, or for its sign.
    word = not b5 and (narrow or k == 31)
    width = 32 if word else 64
    x = scalar_value._read(values, reg, not word)
    zero = row.tag == "tbz"
    if k == width - 1:
        prop = f"0 ≤ {x}.toInt" if zero else f"{x}.toInt < 0"
        kind = "sign"
    else:
        prop = f"{x} &&& {1 << k}#{width} {'=' if zero else '≠'} 0#{width}"
        kind = "bit"
    name = kind + ("X" if b5 else "W" if word else "L") + ("Clear" if zero else "Set")
    return prop, name


@dataclass(frozen=True)
class Reached:
    """Lean names for the state in front of the last instruction of a block, and how it is reached."""
    run: str
    log: str
    state: str
    cur: str
    snap: str
    out: str


class Flow:
    """structs, types and fixed are set by struct_flow.py: loads, the types of further names, and known branches."""
    structs = None
    scope = "(fun _ => False)"
    given = ""

    def __init__(self, rows, interface, program):
        self.types = {}
        self.rows, self.interface, self.program = rows, interface, program
        self.nodes = {node.start: node for node in program.blocks}
        self.order = [node.start for node in program.blocks]
        self.index = {(s.words, s.stop): i for i, s in enumerate(program.paths)}
        self.narrow = all(w < 64 for w in interface.input_bits)
        self.result = interface.result
        self.sides = {}
        self._meet()
        self._live()
        self._values()
        self._parameters()

    # Control flow.

    def _meet(self):
        """The first block that every way from here to the return runs through, if any."""
        rank = {b: i for i, b in enumerate(self.order)}
        rank[None] = len(rank)
        self.meet = {}
        for b in reversed(self.order):
            ways = set(self.nodes[b].successors) or {None}
            while len(ways) > 1:
                early = min(ways, key=rank.get)
                ways = ways - {early} | {self.meet[early]}
            self.meet[b], = ways

    def _live(self):
        """Registers and flags read before they are written again."""
        self.live = {}
        for b in reversed(self.order):
            node = self.nodes[b]
            live = {self.result} if node.kind == "ret" else set()
            for j in node.successors:
                live |= self.live[j]
            for step in reversed(node.steps):
                if step.tag == "ret":
                    continue
                live -= step.writes
                if step.flags_out:
                    live.discard("NZCV")
                live |= step.reads
                if step.flags_in:
                    live.add("NZCV")
            self.live[b] = live

    # Values.

    def _values(self):
        """Give each block the names of the values it finds in the registers."""
        self.at, self.out, self.joins, self.prop = {}, {}, {}, {}
        count = 0
        arriving = {b: [] for b in self.order}
        for b in self.order:
            node, live = self.nodes[b], self.live[b]
            regs = sorted(live - {"NZCV"})
            fresh = {}
            if not arriving[b]:
                values = {r: self.interface.scalar_inputs.get(r) for r in regs}
                flags = None
            else:
                values = {}
                for r in regs:
                    names = {self.out[p].values.get(r) for p in arriving[b]}
                    if None in names:
                        break
                    if len(names) == 1:
                        values[r], = names
                    else:
                        values[r] = fresh[r] = f"y{count}"
                        count += 1
                found = {self.out[p].flags for p in arriving[b]} if "NZCV" in live else {None}
                if len(found) > 1:
                    raise Gap(b, self.rows[b].tag, "model",
                              "a condition is read after two different comparisons meet")
                flags, = found
            if None in values.values() or len(values) != len(regs):
                r = next(r for r in regs if values.get(r) is None)
                raise Gap(node.words[-1], self.rows[node.words[-1]].tag, "model",
                          "undeclared result register" if r == self.result else f"undeclared operands [{r}]")
            self.joins[b] = fresh
            nzcv = "fl" if flags is None else f"some {flags.term}"
            start = f"(⟨g, s.regs.SP_EL0, {nzcv}, (initial s).V⟩ : StateSnap)"
            self.at[b] = Entry(values, {r: f"h{r}" for r in regs}, start, "g", flags, True)
            done = reduce(self.program, self._body(node), node.body, self.at[b], self._loads(b))
            self.out[b] = done
            if node.kind == "branch":
                self.prop[b] = self._condition(node, done)
            for j in node.successors:
                arriving[j].append(b)

    def _loads(self, b):
        return None

    def _body(self, node):
        """Index of the recorded segment before the branch or return."""
        stop = node.successors[0] if node.last is None else node.last
        return self.index[node.body, stop] if node.body else None

    def _condition(self, node, done):
        """The branch condition on values, and lines that prove `ready : <condition code> = decide _`."""
        word = node.last
        row, values, n = self.rows[word], done.values, len(node.body)
        if row.tag == "condBranch":
            if done.flags is None:
                raise Gap(word, row.tag, "model", "missing incoming NZCV")
            cond, p = row.fields[-1], done.flags.word
            prop, proof = done.flags.compared.condition(cond)
            return prop, [f"have ready : condHolds {cond}#4 f{p} = decide ({prop}) := {proof}"]
        reg = row.fields[-1]
        if reg == 31 or reg not in values:
            raise Gap(word, row.tag, "model", f"undeclared operands [{reg}]")
        read = [f"have operand : {done.g}[{reg}] = {values[reg]} := {done.read(reg, self.at[node.start].rules, n)}"]
        if row.tag in ("cbz", "cbnz"):
            sf = row.fields[0]
            prop = f"{scalar_value._read(values, reg, sf)} {'=' if row.tag == 'cbz' else '≠'} 0#{64 if sf else 32}"
            test = f"cbzIsZero {sf}#1 {reg} {done.g}"
            proof = f"CompareValue.{row.tag}{'X' if sf else 'W'} _ {reg} (by decide) operand"
        else:
            b5, b40 = row.fields[:2]
            prop, name = _bit(row, values, self.narrow)
            test = f"tbzIsZero {b5}#1 {b40}#5 {reg} {done.g}"
            proof = f"BranchValue.{name} _ {reg} (by decide) operand {b40} (by decide)"
        if row.tag in ("cbnz", "tbnz"):
            test = f"(!{test})"
        return prop, [*read, f"have ready : {test} = decide ({prop}) := {proof}"]

    def _parameters(self):
        """Names bound by each theorem, and the subset that the value and the count depend on."""
        self.names, self.value_args, self.step_args = {}, {}, {}
        self.value_def, self.step_def = {}, {}
        for b in reversed(self.order):
            entry, node, done = self.at[b], self.nodes[b], self.out[b]
            names = {x for v in entry.values.values() for x in _names(v)} | set(self.types)
            if entry.flags is not None:
                names |= _names(entry.flags.term) - {let.split()[1] for let in entry.flags.lets}
            names = self.names[b] = sorted(names, key=lambda x: (x not in self.types, x[0] != "x", x[0], int(x[1:] or 0)))
            n = f"{len(node.body)} + 1" if node.body else "1"
            if node.kind == "ret":
                value, steps, prop = done.values[self.result], n, ""
            elif node.kind in ("next", "known"):
                j, = node.successors
                size = n if node.kind == "known" else len(node.body)
                value, steps, prop = self._call("value", b, j), f"{size} + {self._call('steps', b, j)}", ""
            else:
                prop = self.prop[b][0]
                yes, no = (self._call("steps", b, j) for j in node.successors)
                steps = f"{n} + (if {prop} then {yes} else {no})"
                value = self._branch_value(b)
            for text, args, store, kind, width in (
                    (value, self.value_args, self.value_def, "value", "BitVec 64"),
                    (steps, self.step_args, self.step_def, "steps", "Nat")):
                model, needed = _live(done.model, text)
                args[b] = [x for x in names if x in needed]
                store[b] = definition(f"{kind}{b}", args[b], needed, [*model, text], width, self.types)

    def _join(self, b):
        """Registers that the two sides of the branch at b set to different values, where they meet."""
        j = self.meet[b]
        if j is None:
            return None
        names = [(r, y) for r, y in self.joins[j].items() if y in self.value_args[j]]
        if len(names) > JOINED:
            return None
        try:
            return j, [(y, *(self._side(b, side, j, r) for side in self.nodes[b].successors))
                       for r, y in names]
        except _Long:
            return None

    def _branch_value(self, b):
        prop = self.prop[b][0]
        joined = self._join(b)
        if joined is None:
            yes, no = (self._call("value", b, j) for j in self.nodes[b].successors)
            return f"if {prop} then {yes} else {no}"
        j, names = joined
        lines = [f"let {y} : BitVec 64 := {self._choose(prop, yes, no)}" for y, yes, no in names]
        return "\n".join([*lines, " ".join([f"value{j}", *self.value_args[j]])])

    @staticmethod
    def _choose(prop, yes, no):
        return yes if yes == no else f"if {prop} then {yes} else {no}"

    def _passed(self, kind, b, j):
        """Arguments of a function of block j on the edge from b."""
        names = {y: r for r, y in self.joins[j].items()}
        args = {"value": self.value_args, "steps": self.step_args, "run": self.names}[kind][j]
        return [self.out[b].values[names[x]] if x in names else x for x in args]

    def _call(self, kind, b, j):
        args = self._passed(kind, b, j)
        return f"({' '.join([kind + str(j), *args])})" if args else f"{kind}{j}"

    # The value as one expression.

    def _side(self, b, j, stop, reg):
        """The value of reg on reaching stop, after the edge from b to j."""
        if j == stop:
            return self.out[b].values[reg]
        key = b, j, stop, reg
        if key not in self.sides:
            try:
                self.sides[key] = self._text(*key)
            except _Long:
                self.sides[key] = None
        if self.sides[key] is None:
            raise _Long
        return self.sides[key]

    def _text(self, b, j, stop, reg):
        items, final = self._expression(j, stop, reg)
        # A name for the meeting of several ways is not needed on one of them.
        here = {y: self.out[b].values[r] for r, y in self.joins[j].items()}

        def put(text):
            return re.sub(r"\by\d+\b", lambda m: here.get(m[0], m[0]), text)
        lines, final, _ = shorten([tuple(map(put, item)) for item in items], put(final))
        text = "; ".join([*lines, final])
        if len(text) > LIMIT:
            raise _Long
        return f"({text})" if lines or final.startswith("if ") else final

    def _expression(self, b, stop, reg):
        """Bindings and value of reg from block b until stop, or of the result at the return."""
        node, done = self.nodes[b], self.out[b]
        if node.kind == "ret":
            return done.model, done.values[self.result]
        if node.kind in ("next", "known"):
            j, = node.successors
            return done.model, self._side(b, j, stop, reg)
        prop, sides = self.prop[b][0], node.successors
        joined = None if self.meet[b] == stop else self._join(b)
        if joined is None:
            return done.model, self._choose(prop, *(self._side(b, j, stop, reg) for j in sides))
        j, names = joined
        items = []
        for y, yes, no in names:
            text = self._choose(prop, yes, no)
            items.append((y, f"let {y} : BitVec 64 := {text}", text))
        more, final = self._expression(j, stop, reg)
        return [*done.model, *items, *more], final

    # Proofs.

    def _context(self, b):
        """Statement of the theorem for block b."""
        entry = self.at[b]
        words = " ".join(x for x in self.names[b] if x not in self.types)
        binders = "".join(f"{{{x} : {self.types[x]}}} " for x in self.names[b] if x in self.types)
        binders += f"{{{words} : BitVec 64}} " if words else ""
        known = [f"(h{r} : g[{r}] = {v})" for r, v in sorted(entry.values.items())]
        if entry.flags is not None:
            known.append(f"(flagsIn : fl = some {entry.flags.term})")
        known = "\n    ".join(["", *known]) if known else ""
        value = " ".join([f"value{b}", *self.value_args[b]])
        steps = " ".join([f"steps{b}", *self.step_args[b]])
        return f"""theorem block{b} {{img : Image}} {{plan : AccessPlan}} {{E : Env}} (l : Loaded img plan E)
    (good : E.Safe) (det : CodeDet E.code) {{s : State}} (low : E.ret.toNat < 2^55)
    (lr : s.regs.gpr[30] = E.ret) {binders}{self._facts()}{{g : Vector (BitVec 64) 31}}
    {{fl : Option (BitVec 4)}} {{u : State}} (cur : At E (site img {b}) u)
    (snap : atSnap s ⟨g, s.regs.SP_EL0, fl, (initial s).V⟩ u)
    (kept : ∀ j (hj : j < 31), {self.other} → g[j] = s.regs.gpr[j]){known} :
    BranchValue.Ends plan E {self.scope} (Final s) ({steps}) u ({value}) := by"""

    def _facts(self):
        return ""

    @property
    def other(self):
        return f"j ≠ {self.result}" if self.exact else f"{self.keep} ≤ j"

    def _theorem(self, b):
        node, entry, done = self.nodes[b], self.at[b], self.out[b]
        n, start = len(node.body), entry.start
        proof = []
        if entry.flags is not None:
            p = entry.flags.word
            proof.extend(["subst flagsIn", *entry.flags.lets])
            known = "rfl"
            if self.rows[p].tag in flag_value.CONDITIONAL:
                proof.append(f"have opened{p} : {start}.fl = some f{p} := rfl")
                known = flag_value.read_back(f"opened{p}")
            proof.append(f"have flags{p} : ({start}.fl.getD 0#4) = f{p} := {known}")
        reached = Reached("Run.refl E u", "BranchValue.nothing", "u", "cur", "snap", start)
        if node.body:
            k = self._body(node)
            proof += ["obtain ⟨u1,run1,cur1,snap1,log1⟩ :=",
                      f"  path{k}.body l good det s {self.scope} {start}{self._arguments(node)} u cur snap"]
            reached = Reached("run1", "log1", "u1", "cur1", "snap1", f"(path{k}.out img {start}{self._data(node)})")
        if node.body and self.structs:
            # The facts about the loads come first.
            proof[-2:-2] = done.proof
        else:
            proof += done.proof
        proof += [f"have kept1 : ∀ j (hj : j < 31), {self.other} → {done.g}[j] = s.regs.gpr[j] := by",
                  "  intro j hj hi",
                  f"  exact (by simp (disch := omega) only [{rewrites(n)}] : {done.g}[j] = g[j]).trans (kept j hj hi)"
                  if n else "  exact kept j hj hi"]
        if node.kind == "ret":
            proof += self._return(node, done, reached)
        else:
            for r in sorted({r for j in node.successors for r in self.live[j]} - {"NZCV"}):
                proof.append(f"have out{r} : {done.g}[{r}] = {done.values[r]} := {done.read(r, entry.rules, n)}")
            if any("NZCV" in self.live[j] for j in node.successors):
                proof.append(f"have flagsOut : {reached.out}.fl = some {done.flags.term} := "
                             f"{done.held or f'congrArg some flags{done.flags.word}'}")
            if node.kind == "next":
                j, = node.successors
                proof.append(f"exact {self._next(b, j, reached.out, reached.cur, reached.snap)}"
                             f".after {reached.run} {reached.log} rfl rfl")
            elif node.kind == "known":
                proof += self._known(node, done, reached)
            else:
                proof += self._sides(node, done, reached)
        return budget(n, self.structs) + self._context(b) + "\n" + indent("\n".join(proof), "  ")

    def _data(self, node):
        return ""

    def _arguments(self, node):
        return self._flags_known(node)

    def _sides(self, node, done, reached):
        """Take the branch both ways. The condition picks the count and the value of that side."""
        b, n, row = node.start, len(node.body), self.rows[node.last]
        prop, lines = self.prop[b]
        proof = [*lines, f"by_cases edge : {prop}"]
        total, size = (("(run1.append run2) (log1.append log2)", f"{n} + 1") if n else ("run2 log2", "1"))
        for take, j in zip((True, False), node.successors):
            k = self.index[(node.last,), j]
            guard = f"(ready.trans (decide_eq_{str(take).lower()} edge))"
            if row.tag == "condBranch":
                p = done.flags.word
                guard = (f"(show ∃ nzcv, {reached.out}.fl = some nzcv ∧ condHolds {row.fields[-1]} nzcv = "
                         f"{str(take).lower()} from\n      ⟨f{p}, {done.held or f'congrArg some flags{p}'}, {guard}⟩)")
            proof += ["· obtain ⟨u2,run2,cur2,snap2,log2⟩ :=",
                      f"    path{k}.body l good det s {self.scope} {reached.out} {guard} "
                      f"{reached.state} {reached.cur} {reached.snap}",
                      f"  exact {self._next(b, j, f'(path{k}.out img {reached.out})', 'cur2', 'snap2')}.after {total}",
                      f"    ({self._same_count(b, take, size)})",
                      f"    ({self._same_value(b, j, take)})"]
        return proof

    @staticmethod
    def _flags_known(node):
        """The segment asks that the flags are known when its first reader comes before any writer."""
        for i, step in zip(node.body, node.steps):
            if step.flags_in:
                return " rfl"
            if step.flags_out or step.tag == "jump":
                return ""
        return ""

    def _same_count(self, b, take, size):
        prop = self.prop[b][0]
        yes, no = (self._call("steps", b, i) for i in self.nodes[b].successors)
        rule = "ite_eq_left" if take else "ite_eq_right"
        return (f"congrArg (fun n => {size} + n) ({rule} edge).symm :\n      "
                f"{size} + {yes if take else no} = {size} + (if {prop} then {yes} else {no})")

    def _same_value(self, b, j, take):
        prop = self.prop[b][0]
        rule = "(ite_eq_left edge).symm" if take else "(ite_eq_right edge).symm"
        joined = self._join(b)
        if joined is None:
            yes, no = (self._call("value", b, i) for i in self.nodes[b].successors)
            return f"({rule} : {yes if take else no} = if {prop} then {yes} else {no})"
        meet, names = joined
        if not names:
            return "rfl"
        args = self.value_args[meet]
        proof = f"congrArg (fun ({' '.join(y for y, _, _ in names)} : BitVec 64) => {' '.join([f'value{meet}', *args])})"
        chosen, whole = {}, {}
        for k, (y, yes, no) in enumerate(names):
            same = "rfl" if yes == no else rule
            proof = f"{proof} {same}" if not k else f"congr ({proof}) {same}"
            chosen[y] = f"({yes if take else no})"
            whole[y] = f"({self._choose(prop, yes, no)})"
        left, right = (" ".join([f"value{meet}", *(side.get(x, x) for x in args)]) for side in (chosen, whole))
        return f"({proof} :\n      {left} =\n      {right})"

    def _next(self, b, j, out, cur, snap):
        """The theorem of the next block, at the registers and flags left by this one."""
        names = "".join(f" ({x} := {v})" for x, v in zip(self.names[j], self._passed("run", b, j)))
        facts = "".join(f" out{r}" for r in sorted(self.live[j] - {"NZCV"}))
        if "NZCV" in self.live[j]:
            facts += " flagsOut"
        if cur != "cur":
            # With the type stated first, Lean compares two states field by field. Without it, Lean unfolded
            # the values of the whole path: two functions with some 20 steps did not end in 900 seconds.
            state = f"⟨{out}.g, s.regs.SP_EL0, {out}.fl, (initial s).V⟩"
            # As a step of its own: `(show ... from ...)` inside the call is as slow as without a type.
            snap = f"(by have typed : atSnap s {state} {cur.replace('cur', 'u')} := {snap}; exact typed)"
        return f"(block{j} l good det low lr{self.given}{names} (g := {out}.g) (fl := {out}.fl)\n    {cur} {snap} kept1{facts})"

    def _return(self, node, done, reached):
        bits, r, g, out = self.interface.result_bits, self.result, done.g, reached.out
        value = " ".join([f"value{node.start}", *self.value_args[node.start]])
        # The rewriting ends at the computed value. The definition of valueN is unfolded here.
        proof = [f"have reached : {g}[{r}] = {done.values[r]} := "
                 f"{done.read(r, self.at[node.start].rules, len(node.body))}",
                 f"have answer : {g}[{r}] = {value} := reached",
                 f"have finish : ∀ dst, atSnap s {out} dst → Final s ({value}) dst := by",
                 "  intro dst h"]
        if self.exact:
            proof.extend([
                "  refine ⟨h.1, h.2.1.trans ?_, h.2.2.1, trivial, h.2.2.2.2⟩",
                f"  change {g} = s.regs.gpr.setIfInBounds {r} ({value})",
                "  apply Vector.ext",
                "  intro j hj",
                f"  by_cases e : j = {r}",
                "  · subst j",
                "    rw [Vector.getElem_setIfInBounds_self]",
                "    exact answer",
                "  · rw [Vector.getElem_setIfInBounds_ne hj (Ne.symm e)]",
                "    exact kept1 j hj e"])
        else:
            same = "answer" if bits == 64 else f"congrArg (fun z : BitVec 64 => z.extractLsb' 0 {bits}) answer"
            proof.append(f"  exact ⟨_, ⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩, kept1, {same}⟩")
        proof.append(emit_exit(self.rows, node.last, out=out, run=reached.run, cursor=reached.cur,
                               snap=reached.snap, log=reached.log,
                               saved="kept1 30 (by decide) (by decide)", post="finish",
                               cost="rfl"))
        return proof

    def emit(self):
        a = self.interface
        self.keep, self.exact = preserve_from(self.rows), exact_scalar(self.rows, a)
        inputs = list(a.scalar_inputs.values())
        first = self.order[0]
        try:
            model, final = self._expression(first, None, self.result)
        except _Long:
            raise Gap(first, self.rows[first].tag, "model",
                      "too many paths share code after an early exit to show the value") from None
        lines, final, needed = shorten(model, final)
        if sum(map(len, lines)) + len(final) > LIMIT:
            raise Gap(first, self.rows[first].tag, "model", "the value is too long to show")
        args = " ".join(inputs)
        registers = {x: f"s.regs.gpr[{r}]" for r, x in a.scalar_inputs.items()}
        steps = " ".join([f"steps{first}", *(registers[x] for x in self.step_args[first])])
        cost = BranchCost("\n\n".join(self.step_def[b] for b in reversed(self.order)), steps)
        blocks = "\n\n".join(self.value_def[b] for b in reversed(self.order))
        proofs = "\n\n".join(self._theorem(b) for b in reversed(self.order))
        model_args = a.model_args(inputs)
        entry = "".join(f" ({x} := {registers[x]})" for x in self.names[first])
        facts = " rfl" * len(self.at[first].values)
        whole = " ".join(["scalarValue", *(registers[x] for x in inputs)])
        return cost, f"""{definition("scalarValue", inputs, needed, [*lines, final])}

{blocks}

abbrev Final (s : State) (value : BitVec 64) : State → Prop := Done s {project("value", a.result_bits)}

{proofs}

theorem prove (img : Image) (shape : {a.shape}) (f : {a.scalar_type})
    (fit : shape = abi) (value : ∀ {args}, {project(f"scalarValue {args}", a.result_bits)} = f {model_args}) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s l good det start low lr
  have run := block{first} l good det low lr{entry} start (startSnap s) (fun _ _ _ => rfl){facts}
  have same : {project(whole, a.result_bits)} = f {a.model_args(registers[x] for x in inputs)} :=
    value {' '.join(registers[x] for x in inputs)}
  obtain ⟨dst,run,log,stop,post⟩ := run
  refine ⟨dst,run,log,stop,?_⟩
  rw [← same]
  exact post
"""
