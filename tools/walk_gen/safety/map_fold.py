# SPDX-License-Identifier: Apache-2.0
"""Prove element-wise writes over the recorded paths, in either direction.

With count = i + 1 + k all addresses, cursors and counts are identities of
BitVec 64 in i, k and the entry registers, so no addressing idiom has its own
proof. The memory argument is StoreLoop.Mapped, the value argument StoreLoop.Low.
"""
import re
from textwrap import indent

from . import flag_value, loop_condition
from .array_fold import _flag_test, _update
from .loop_join import Arm, emit as join
from .loop_memory import access, effective
from .loop_stop import REVERSED_ORDER
from .map_plan import (_advanced, _array, _atom, _entry, _loaded, _tests, _transfer, _visiting,
                       analyze)
from .map_value import low
from .scalar import operation

def result_term(plan, prefix="xs."):
    """What the author's model must equal, as a term over the request."""
    a, lists = plan.interface, plan.interface.lists
    text = plan.result
    for x in a.scalars:
        text = text.replace(f"xs.{x.field}", prefix + x.field)
    ty = f"BitVec {a.dst.bits}"
    names = [f"{prefix}{x.field}" for x in lists]
    if not lists:
        return f"List.replicate {prefix}count ({text} : {ty})"
    if len(lists) == 1:
        if text == f"e{lists[0].index}":
            return names[0]
        return f"{names[0]}.map (fun e{lists[0].index} => {text})"
    if len(lists) == 2:
        x, y = (f"e{x.index}" if x.index in plan.used else "_" for x in lists)
        return f"List.zipWith (fun {x} {y} => {text}) {names[0]} {names[1]}"
    x, y, z = lists
    # Whole names only: `e3` is also inside `reverse32`.
    pair = text
    for e, part in ((y, "p.1"), (z, "p.2")):
        pair = re.sub(rf"\be{e.index}\b", part, pair)
    return f"List.zipWith (fun e{x.index} p => {pair}) {names[0]} ({names[1]}.zip {names[2]})"


def _types(plan):
    a, w = plan.interface, plan.interface.size
    ty = f"BitVec {a.dst.bits}"
    fields = "\n".join([f"  {x.field} : List (BitVec {x.bits})" for x in a.lists] +
                       [f"  {x.field} : BitVec {x.bits}" for x in a.scalars])
    if a.lists:
        count = f"\nabbrev Request.count (xs : Request) := xs.{a.lists[0].field}.length"
    else:
        count, fields = "", "  count : Nat\n" + fields
    roots = "\n".join(f"abbrev source{x.index} (s : State) := s.regs.gpr[{x.reg}]" for x in a.sources)
    spans = " ∨ ".join(f"(m < {size} ∧ q = StoreLoop.lane ({root} s) {size} j + BitVec.ofNat 64 m)"
                       for root, size in [("dest", w)] + [(f"source{x.index}", x.size) for x in a.sources])
    facts = [f"bound : s.regs.gpr[{a.bound}] = dest s + BitVec.ofNat 64 ({w} * xs.count)" if a.end else
             f"len : s.regs.gpr[{a.bound}].toNat = xs.count",
             f"low : (dest s).toNat + {w} * xs.count ≤ 2^55",
             f"aligned : (dest s).toNat % {w} = 0"]
    facts += [f"size{x.index} : xs.{x.field}.length = xs.count" for x in a.lists[1:]]
    if a.dst.view == "rw":
        facts.append(f"cells : StoreLoop.Words (initial s).V (dest s) {w} xs.{a.dst.field}")
    for x in a.sources:
        rule = (f"StoreLoop.ApartOrSame (dest s) (source{x.index} s) ({w} * xs.count)" if x.same else
                f"Versions.Apart (dest s) ({w} * xs.count) (source{x.index} s) ({x.size} * xs.count)")
        facts += [f"sep{x.index} : {rule}",
                  f"aligned{x.index} : (source{x.index} s).toNat % {x.size} = 0",
                  f"read{x.index} : ∀ i < xs.count, ReadOK s (initial s).V (StoreLoop.lane (source{x.index} s) {x.size} i) {x.size}"
                  f" (xs.{x.field}[i]?.getD 0)"]
    facts += [f"value{x.index} : s.regs.gpr[{x.reg}].setWidth {x.bits} = xs.{x.field}" for x in a.scalars]
    facts.append(f"write : ∀ i < xs.count, WriteNormalOK E s (StoreLoop.lane (dest s) {w} i) {w}")
    facts = "\n".join("  " + x for x in facts)
    lets = "".join(f"  let e{x.index} := xs.{x.field}[j]?.getD 0\n" for x in a.lists if x.index in plan.used)
    lists = [f"xs.{x.field}" for x in a.lists]
    fun = " ".join(f"e{x.index}" if x.index in plan.used else "_" for x in a.lists)
    if not lists:
        close = "StoreLoop.at_replicate 0 hj"
    elif len(lists) == 1:
        close = f"StoreLoop.at_map (fun {fun} => {plan.result}) {lists[0]} 0 0 hj"
        if plan.result == fun:
            close = "rfl"
    else:
        sizes = " ".join(f"(inp.size{x.index}.symm ▸ hj)" for x in a.lists[1:])
        close = (f"StoreLoop.at_zip{'3' if len(lists) == 3 else ''} (fun {fun} => {plan.result}) "
                 f"{' '.join(lists)} {'0 ' * (len(lists) + 1)}hj {sizes}")
    if len(lists) > 1:
        sizes = "".join(f"have := inp.size{x.index}; " for x in a.lists[1:])
        more = ", List.length_zip" * (len(lists) > 2)
        length = (f"by {sizes}have first : xs.count = {lists[0]}.length := rfl; "
                  f"simp only [result, List.length_zipWith{more}]; omega")
    else:
        length = ("List.length_replicate" if not lists else
                  "rfl" if plan.result == fun else "List.length_map _")
    head = " ∧ ".join(plan.head("i"))
    pointer = f"g[{a.dst.reg}] = dest s ∧ " if a.returns else ""
    return f"""structure Request where
{fields}
{count}

abbrev dest (s : State) := s.regs.gpr[{a.dst.reg}]
{roots}
def dataScope (s : State) (xs : Request) (q : BitVec 64) : Prop :=
  ∃ j < xs.count, ∃ m, {spans}

structure Input (E : Env) (s : State) (xs : Request) : Prop where
{facts}

def out (xs : Request) (j : Nat) : BitVec ({w} * 8) :=
{lets}  {plan.result}

def result (xs : Request) : List ({ty}) := {result_term(plan)}

abbrev Memory (s : State) (xs : Request) (i : Nat) (V : Bytes) :=
  StoreLoop.Mapped (initial s).V V (dest s) {w} xs.count (fun j => {plan.seen}) (out xs)

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), 18 ≤ j → g[j] = s.regs.gpr[j]

def Head (s : State) (xs : Request) (i : Nat) (u : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ Same s g ∧ Memory s xs i V ∧
    {head}

def Done (s : State) (xs : Request) (u : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ Same s g ∧ {pointer}
    StoreLoop.WordOutput (initial s).V V (dest s) {w} xs.count (result xs)

variable {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{xs : Request}}

theorem Input.begin (inp : Input E s xs) : Memory s xs 0 (initial s).V :=
  StoreLoop.Mapped.start inp.low (by intro j hj; omega)

theorem Input.output (inp : Input E s xs) {{V : Bytes}} (mem : Memory s xs xs.count V) :
    StoreLoop.WordOutput (initial s).V V (dest s) {w} xs.count (result xs) :=
  mem.output (by intro j hj; omega) ({length}) (fun j hj => {close})
"""


class _Walk:
    """Emit the facts of one path in execution order."""

    def __init__(self, plan, path, lemmas):
        self.lemmas = lemmas
        self.plan, self.path, self.p, self.a = plan, path, plan.program, plan.interface
        self.body = path.kind in ("back", "exit")
        self.names, self.lines, self.loads = ["origin"], [], []
        self.prev, self.before, self.stored = "t", {}, False
        self.left = {"skip": "0", "enter": "xs.count", "exit": "0", "back": "k"}[path.kind]
        self.count = {"skip": "0", "enter": "xs.count", "exit": "(i+1+0)", "back": "(i+1+k)"}[path.kind]
        self.state = _visiting(plan.heads) if self.body else _entry(self.a)
        self.facts = [f"head{h.reg}" for h in plan.heads] if self.body else []

    def add(self, *lines):
        self.lines += lines

    def read(self, reg, name, prev=None, names=None, state=None):
        """Derive the term that a register holds from the reaching definitions."""
        prev, names, state = prev or self.prev, names or self.names, state or self.state
        rules = ", ".join([*reversed(names), "Vector.getElem_setIfInBounds_ne", "Vector.getElem_setIfInBounds_self",
                           *self.facts])
        self.add(f"have {name} : {prev}.g[{reg}] = {state[reg].raw} := by",
                 f"  simp (disch := decide +kernel) only [{rules}]")
        return name

    def ring(self, left, right, given=None):
        """Prove left = right over words, apart from the path context. Return its application."""
        a = self.a
        roots = {"dest s": a.dst.reg, **{f"source{x.index} s": x.reg for x in a.sources}}

        def plain(text):
            for name, reg in roots.items():
                text = text.replace(name, f"r{reg}")
            return re.sub(r"s\.regs\.gpr\[(\d+)\]", r"r\1", text).replace("xs.count", "n")
        total = f"BitVec.ofNat 64 ({f'{a.size} * ' if a.end else ''}{self.count})"
        count = plain(f"s.regs.gpr[{a.bound}] = " + ("dest s + " if a.end else "") + total)
        goal = f"{plain(left)} = {plain(right)}"
        same = f" (same : {plain(given[0])} = {plain(given[1])})" if given else ""
        text = " ".join((count, goal, same))
        regs = sorted({int(x) for x in re.findall(r"\br(\d+)\b", text)})
        nats = [x for x in ("i", "k", "n") if re.search(rf"\b{x}\b", text)]
        name = f"ring{len(self.lemmas)}"
        at = " at cnt same ⊢" if given else " at cnt ⊢"
        self.lemmas.append(
            f"private theorem {name} ({' '.join(f'r{x}' for x in regs)} : BitVec 64)"
            + (f" ({' '.join(nats)} : Nat)" if nats else "") + f"\n    (cnt : {count}){same} :\n    {goal} := by\n"
            f"  (try simp only [StoreLoop.lane, BitVec.ofNat_add, BitVec.ofNat_mul, Scalar.shiftFactor,\n"
            f"    Nat.reducePow]{at}) <;> grind")
        actual = [f"s.regs.gpr[{x}]" for x in regs] + [{"n": "xs.count"}.get(x, x) for x in nats]
        return f"({name} {' '.join(actual)} cnt{' same' if given else ''})"

    def start(self):
        a, plan, kind = self.a, self.plan, self.path.kind
        w = a.size
        bound = f"s.regs.gpr[{a.bound}]"
        if self.body:
            self.add("rintro u start ⟨g,V,snap,kept,mem," + ",".join(self.facts) + "⟩",
                     "obtain ⟨k,rem⟩ : ∃ k, xs.count = i+1+k := ⟨xs.count-(i+1), by omega⟩")
            if kind == "exit":
                self.add("obtain rfl : k = 0 := by omega")
            index = ("k" if kind == "back" else "0") if plan.down else "i"
            self.index = index
            self.add(f"have here : {index} < xs.count := by omega",
                     f"have fresh : ¬ ({plan.seen.replace('j', index)}) := by omega",
                     "let t : StateSnap := ⟨g,s.regs.SP_EL0,none,V⟩", "have origin : t.g = g := rfl",
                     f"have wr := inp.write {index} here")
            for x in a.lists:
                self.add(f"let e{x.index} := xs.{x.field}[{index}]?.getD 0")
        else:
            self.add("intro u start snap", "let t := initial s", "have origin : t.g = s.regs.gpr := rfl")
        size = f"{w} * {self.count}" if a.end else self.count
        self.add(f"have total : xs.count = {self.count} := by omega")
        self.add("have room := inp.low")
        if a.end:
            self.add(f"have cnt : {bound} = dest s + BitVec.ofNat 64 ({size}) := by", "  rw [inp.bound, total]")
        else:
            self.add(f"have cnt : {bound} = BitVec.ofNat 64 ({size}) := by", "  apply BitVec.eq_of_toNat_eq",
                     "  rw [inp.len, BitVec.toNat_ofNat]", "  omega")

    def access(self, j):
        a, row = self.a, self.p.rows[j]
        w = self.p.windows[j]
        array, _ = _array(a, w)
        own = array is a.dst
        root = "dest s" if own else f"source{array.index} s"
        g, size = f"{self.prev}.g", array.size
        address, loc = effective(row, self.prev), f"StoreLoop.lane ({root}) {size} {self.index}"
        base, at = self.read(w.base, f"base{j}"), self.state[w.base].raw
        if w.index is None:
            _, _, _, off, wb = access(row)
            tail = "" if wb is not None else f" + BitVec.ofInt 64 ({off})" if off else " + 0#64"
            self.add(f"have loc{j} : {address} = {loc} := by", f"  change {g}[{w.base}]{tail} = _",
                     f"  rw [{base}]; exact {self.ring(_atom(at) + tail, loc)}")
        else:
            index = self.read(w.index, f"index{j}")
            self.add(f"have loc{j} : {address} = {loc} := by")
            scaled = row.tag not in ("ldrbReg", "strbReg")
            shift = (size.bit_length() - 1) if scaled and row.fields[-3] else 0
            if scaled:
                self.add(f"  have offset : regOffsetG {w.index} {row.fields[-4]} {shift} {g} = "
                         f"{g}[{w.index}] <<< ({shift} : Nat) :=",
                         "    CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx",
                         f"      {w.index} {shift} (by decide) (IsaWitness.Release.Export.KitL1.onGpr {g})",
                         "  rw [offset]", f"  change {g}[{w.base}] + _ = _")
            else:
                self.add(f"  change {g}[{w.base}] + {g}[{w.index}] = _")
            step = _atom(self.state[w.index].raw) + (f" <<< ({shift} : Nat)" if scaled else "")
            self.add(f"  rw [{base}, {index}]; exact {self.ring(f'{_atom(at)} + ({step})', loc)}")
        aligned = "inp.aligned" if own else f"inp.aligned{array.index}"
        choice = [x.index for x in a.sources]
        side = "⟨hm,rfl⟩"
        order = [0, *choice]
        at = order.index(0 if own else array.index)
        if len(order) > 1:
            side = "(" + "Or.inr (" * at + (f"Or.inl {side}" if at + 1 < len(order) else side) + ")" * at + ")"
        if not own:
            self.add(f"have rd{j} := inp.read{array.index} {self.index} here")
        low = "wr.access.low" if own else f"rd{j}.low"
        self.add(f"have span{j} : SpanAt (dataScope s xs) {address} {size} {size} := by", f"  rw [loc{j}]",
                 f"  refine ⟨{low}, StoreLoop.lane_aligned _ _ (by decide) {aligned}, ?_⟩",
                 f"  intro m hm; exact ⟨{self.index}, here, m, {side}⟩")
        if w.write:
            self.add(f"have perm{j} : WriteNormalOK E s {address} {size} := by rw [loc{j}]; exact wr")
            return
        mem = "advanced" if self.stored else "mem"
        if own:
            view = f"mem.old here fresh (inp.cells {self.index} here)"
            normal = "wr.normal"
        else:
            view = (f"mem.source inp.sep{array.index} here fresh rd{j}.bytes" if array.same else
                    f"{mem}.apart inp.sep{array.index} here rd{j}.bytes")
            normal = f"rd{j}.normal"
        self.add(f"have perm{j} : ReadOK s {self.prev}.V {address} {size} e{array.index} := by",
                 f"  rw [loc{j}]; exact ⟨{view},{normal},{low}⟩", f"let d{j} := e{array.index}")
        self.loads.append(f"e{array.index}")

    def store(self, j, nxt):
        a, row, size = self.a, self.p.rows[j], self.a.size
        rn, _, rt, _, wb = access(row)
        address, V, g = effective(row, self.prev), f"{self.prev}.V", f"{self.prev}.g"
        lane = f"StoreLoop.lane (dest s) {size} {self.index}"
        if rt == 31:
            text = f"0#{a.dst.bits}"
            rule = f"StoreLoop.Low.store_zero {V} _ {g} {size} (by decide)"
        else:
            self.read(rt, f"data{j}")
            text, proof = low(self.state[rt].node, a.dst.bits, j, row)
            self.add(f"have low{j} : {g}[{rt}].setWidth ({size} * 8) = ({text} : BitVec ({size} * 8)) :=",
                     f"  StoreLoop.Low.read data{j} ({proof})")
            rule = f"StoreLoop.Low.store {V} _ {g} {rt} {size} (by decide) (by decide) low{j}"
        self.add(f"have patchEq : {nxt}.V = patch {V} ({lane}) {size}",
                 f"    (fun j => (({text} : BitVec ({size} * 8))).extractLsb' (8 * j) 8) := by",
                 f"  rw [← loc{j}]; exact {rule}",
                 f"have advanced : Memory s xs (i+1) {nxt}.V := by", "  rw [patchEq]",
                 "  exact mem.step here (by intro j hj; omega) rfl")
        update = g if wb is None else f"{g}.setIfInBounds {rn} ({g}[{rn}] + {wb}#64)"
        self.add(f"have eq{j} : {nxt}.g = {update} := rfl")
        self.stored = True

    def unequal(self, left, right, step, terms):
        """Two terms that differ by a positive multiple of the stride."""
        left_, right_ = f"left{self.j}", f"right{self.j}"
        zero = self.ring(f"BitVec.ofNat 64 ({step} * {self.left})", "0#64", terms)
        return [f"  have differ : {left} ≠ {right} := by", "    intro same", f"    rw [{left_}, {right_}] at same",
                f"    have size := congrArg BitVec.toNat {zero}",
                "    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at size", "    omega"]

    def remaining(self, i):
        """Recover the old count at the instruction that actually set NZCV."""
        prev, names, state = self.before[i]
        r = self.p.skeleton.counter
        name = self.read(r, f"operand{i}", prev, names, state)
        src = f"{prev}.g[{r}]"
        rhs = f"BitVec.ofNat 64 (1 + {self.left})"
        self.add(f"have count{i} : {src}.toNat = xs.count - i := by",
                 f"  have val : {src} = {rhs} := {name}.trans {self.ring(state[r].raw, rhs)}",
                 "  rw [val, BitVec.toNat_ofNat] <;> omega")
        return src

    def unit(self, j, nxt):
        """A positive count makes CSET NE one at either register width."""
        i = loop_condition.producer(self.p.rows, self.path, j)
        src = self.remaining(i)
        row = self.p.rows[j]
        wide = "true" if row.fields[0] else "false"
        flags = f"({self.prev}.fl.getD 0#4)"
        _, lemma = flag_value.operation(j, row, f"{self.prev}.g", {}, flags=flags, sp=f"{self.prev}.sp")
        rd = row.fields[-1]
        self.add(f"have unit{j} : FlagValue.choose {wide} true false 0#4 {flags} 0#64 0#64 = 1#64 := by",
                 f"  exact FlagValue.nonzeroUnit {wide} {src} (by rw [count{i}]; omega)",
                 f"have eq{j} : {nxt}.g = {self.prev}.g.setIfInBounds {rd} 1#64 := by",
                 f"  have step := {lemma}",
                 f"  exact congrArg (fun z => {self.prev}.g.setIfInBounds {rd} z) (step.trans unit{j})")

    def guard(self, j):
        """Decide a loop test from the terms at the instruction that set the flags."""
        p, row, prev, self.j = self.p, self.p.rows[j], self.prev, j
        taken = dict(self.path.edges)[j] == row.targets[0]
        truth = str(taken).lower()
        done = self.path.kind in ("skip", "exit")
        if row.tag in ("cbz", "cbnz"):
            r = row.fields[-1]
            test = f"cbzIsZero 1#1 {r} {prev}.g"
            shown = f"(!{test})" if row.tag == "cbnz" else test
            value = self.read(r, f"left{j}")
            self.add(f"have guard{j} : {shown} = {truth} := by",
                     f"  have term : {prev}.g[{r}] = BitVec.ofNat 64 {self.left} := by",
                     f"    exact {value}.trans {self.ring(self.state[r].raw, f'BitVec.ofNat 64 {self.left}')}",
                     f"  have n : {prev}.g[{r}].toNat = {self.left} := by",
                     "    rw [term, BitVec.toNat_ofNat] <;> omega",
                     f"  have zero := Loop.zero64 _ {r} (by decide) n",
                     "  have decided := zero.trans "
                     + ("(beq_iff_eq.mpr (by omega))" if done else "(beq_false_of_ne (by omega))"),
                     "  exact " + ("congrArg (fun b => !b) decided" if row.tag == "cbnz" else "decided"))
            return
        i = _tests(p, self.path)[j]
        src, names, state = self.before[i]
        f, tag, step = p.rows[i].fields, row.fields[-1], abs(p.skeleton.step)
        if tag == 8 and p.rows[i].tag == "subsImm":
            operand = self.remaining(i)
            self.add(f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds 8#4 fl = {truth} := by",
                     f"  refine ⟨FlagValue.arithmetic true {operand} 1#64, rfl, ?_⟩",
                     f"  rw [FlagValue.moreThanOne (i := i) (n := xs.count) _ count{i}]",
                     "  simp [hi]")
            return
        canonical = REVERSED_ORDER.get(tag, tag)
        g = f"{src}.g"
        self.add(f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds {tag}#4 fl = {truth} := by")
        mark = len(self.lines)
        if p.rows[i].tag == "subsImm":
            fields = "⟨" + ",".join(map(str, f)) + "⟩"
            rn, right = f[2], f"{f[3] << 12 * f[4]}#64"
            regs = f"(snapRegs (site img {i}) {g} {src}.sp 0#4)"
            self.add(f"  refine ⟨(IsaWitness.Release.Export.KitL1.addSubImmU true {fields} {regs}).2, rfl, ?_⟩")
            self.read(rn, f"left{j}", src, names, state)
            self.add(f"have right{j} : {right} = {right} := rfl")
            terms = state[rn].raw, right
            rule = f"IsaWitness.Release.Export.Walk.Counter.subsImm64 {fields} {regs} rfl"
        else:
            rm, rn = f[2], f[4]
            right = f"{g}[{rm}]"
            self.add(f"  refine ⟨(AddSubShift.result true true ⟨1,0,{rm},0,{rn},31⟩ (IsaWitness.Release.Export.KitL1.onGpr {g})).2, rfl, ?_⟩")
            self.read(rn, f"left{j}", src, names, state)
            self.read(rm, f"right{j}", src, names, state)
            terms = state[rn].raw, state[rm].raw
            rule = f"Loop.cmpZero {g} {rm} {rn} (by decide) (by decide)"
            if canonical in (2, 3):
                cursor, end = (rn, f"left{j}", terms[0]), (rm, f"right{j}", terms[1])
                if tag in REVERSED_ORDER:
                    cursor, end = end, cursor
                index = "(i+1)" if self.body else "0"
                pointer = p.skeleton.kind == "pointer-end"
                root, size = "(dest s)" if pointer else "0#64", step
                now = f"{root} + BitVec.ofNat 64 ({size} * {index})"
                limit = f"{root} + BitVec.ofNat 64 ({size} * {self.count})"
                self.add(f"have now : {g}[{cursor[0]}] = {now} := {cursor[1]}.trans {self.ring(cursor[2], now)}",
                         f"have limit : {g}[{end[0]}] = {root} + BitVec.ofNat 64 ({size} * xs.count) := by",
                         f"  rw [{end[1]}, total]; exact {self.ring(end[2], limit)}",
                         f"have ordered : {g}[{cursor[0]}].toNat ≤ {g}[{end[0]}].toNat := by", "  rw [now, limit]",
                         f"  exact Loop.cursorLe {root} {size} (by omega) (by "
                         + ("exact inp.low" if pointer else "change 0 + _ ≤ _; omega") + ")")
                cmp_rule = "cmpHigher" if tag in REVERSED_ORDER else "cmpOrdered"
                rule = f"Loop.{cmp_rule} {g} {rm} {rn} (by decide) (by decide) ordered"
        self.lines[mark+1:] = ["  " + x for x in self.lines[mark+1:]]
        left = f"{g}[{rn}]"
        self.add(f"  have test := {_flag_test(tag, rule)}",
                 f"  change _ = {'!' if canonical & 1 else ''}({left} == {right}) at test")
        if done:
            self.add(f"  have equal : {left} = {right} := by",
                     f"    rw [left{j}, right{j}]; exact {self.ring(*terms)}",
                     f"  have answer : ({left} == {right}) = true := beq_iff_eq.mpr equal")
        else:
            self.add(*self.unequal(left, right, step, terms),
                     f"  have answer : ({left} == {right}) = false := beq_false_of_ne differ")
        self.add("  rw [test, answer] <;> rfl")

    def run(self, lemma, actual):
        p, a, path = self.p, self.a, self.path
        ns = f"path{p.paths.index(path)}"
        self.start()
        for j in path.words[:path.before_ret]:
            row, nxt = p.rows[j], f"v{j}"
            w = p.windows.get(j)
            if w:
                self.access(j)
            elif row.flow == "branch":
                self.guard(j)
            self.before[j] = (self.prev, tuple(self.names), dict(self.state))
            self.add(f"let {nxt} := {ns}.after{j} img t{''.join(' ' + x for x in self.loads)}")
            if w and w.write:
                self.store(j, nxt)
            elif row.tag == "csinc":
                self.unit(j, nxt)
            elif row.tag == "subsImm" and row.fields[1] != 31:
                rhs, lemma_ = operation(j, row, f"{self.prev}.g", {r: f"{self.prev}.g[{r}]" for r in range(31)},
                                        sp=f"{self.prev}.sp")
                rd = row.fields[1]
                self.add(f"have eq{j} : {nxt}.g = {self.prev}.g.setIfInBounds {rd} ({rhs}) :=",
                         f"  congrArg (fun v => {self.prev}.g.setIfInBounds {rd} v) ({lemma_})")
            else:
                self.add(_update(row, j, self.prev, nxt, self.loads[-1] if w else "d"))
            if w:
                _, _, rt, _, wb = access(row)
                if not w.write:
                    self.state[rt] = _loaded(a, _array(a, w)[0])
                if wb is not None:
                    self.state[w.base] = _advanced(self.state[w.base], wb)
            elif (out := _transfer(j, row, self.state)):
                self.state[out[0]] = out[1]
            self.names.append(f"eq{j}")
            self.prev = nxt
        return self.close(lemma, actual)

    def close(self, lemma, actual):
        p, a, path, prev = self.p, self.a, self.path, self.prev
        touched = sorted({r for b in p.blocks for s in b.steps if s.word in path.words for r in s.writes})
        keep = ", ".join(self.names + [f"show {r} ≠ j by omega" for r in touched])
        self.add(f"have saved : Same s {prev}.g := by", "  intro j hj high",
                 f"  simpa [{keep}] using kept j hj high" if self.body else f"  simp [{keep}]")
        call = f"{lemma} l good det s (dataScope s xs) t {' '.join(actual)}"
        snap = "⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩"
        memory = "advanced" if self.body else "inp.begin"
        if path.returns:
            pointer = self.read(a.dst.reg, "pointer") + "," if a.returns else ""
            last = "i+1" if self.body else "0"
            self.add(f"have last : {last} = xs.count := by omega",
                     f"have finalView : Memory s xs xs.count {prev}.V := by", f"  rw [← last]; exact {memory}",
                     f"refine {call} (Run.refl E u) ?_ start snap low lr",
                     "  (saved 30 (by decide) (by decide)) ?_",
                     "· exact ⟨SysRun.refl E u,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩",
                     "· intro dst h",
                     f"  exact ⟨{prev}.g,{prev}.V,{snap},saved,{pointer}inp.output finalView⟩")
            return "\n".join(self.lines)
        nexts = []
        for h in self.plan.heads:
            name = self.read(h.reg, f"next{h.reg}")
            goal = h.raw("(i+1)" if self.body else "0")
            self.add(f"have keep{h.reg} : {prev}.g[{h.reg}] = {goal} := by")
            if not h.stride:
                self.add(f"  exact {name}")
            elif self.body:
                self.add(f"  exact {name}.trans {self.ring(self.state[h.reg].raw, goal)}")
            else:
                self.add(f"  rw [{name}, Nat.mul_zero, "
                         f"{'BitVec.add_zero' if h.stride > 0 else 'BitVec.sub_zero'}]")
            nexts.append(f"keep{h.reg}")
        self.add(f"obtain ⟨v,r,stop,h,log⟩ := {call} u start snap",
                 f"exact ⟨v,r,stop,⟨{prev}.g,{prev}.V,{snap},saved,{memory},{','.join(nexts)}⟩,log⟩")
        return "\n".join(self.lines)


def _edge(plan, path, proof):
    """One theorem per path keeps every declaration within the same budget."""
    p, kind = plan.program, path.kind
    given, before, after = {
        "skip": ("(hi : xs.count = 0)", "atSnap s (initial s)", None),
        "enter": ("(hi : 0 < xs.count)", "atSnap s (initial s)", "Head s xs 0"),
        "back": ("{i : Nat} (hi : i+1 < xs.count)", "Head s xs i", "Head s xs (i+1)"),
        "exit": ("{i : Nat} (hi : i+1 = xs.count)", "Head s xs i", None)}[kind]
    start = f"(site img {path.words[0]})"
    contract = (f"Loop.ReturnedN plan E (dataScope s xs) {path.cost} {start} ({before}) (Done s xs)" if path.returns else
                f"RecordedContractN plan E (dataScope s xs) {path.cost} {start} (site img {p.skeleton.head})\n"
                f"      ({before}) ({after})")
    ends = "    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)\n" if path.returns else ""
    return f"""theorem {kind}Path {{img : Image}} (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input E s xs)
{ends}    {given} :
    {contract} := by
{indent(proof, "  ")}"""


def _proof(plan):
    p, lemmas, edges = plan.program, [], []

    def choose(kind, _):
        path, = (x for x in p.paths if x.kind == kind)

        def arm(lemma, actual):
            edges.append(_edge(plan, path, _Walk(plan, path, lemmas).run(lemma, actual)))
            name = {"skip": "hzero", "enter": "hpos"}.get(kind, "hi")
            return f"exact {kind}Path l good det inp{' low lr' if path.returns else ''} {name}"
        return Arm(p.paths.index(path), arm)
    joined = join(p, "Head s xs", "xs.count", choose, "Done s xs")
    return _types(plan) + "\n" + "\n\n".join(lemmas + edges) + f"""

def cost (xs : Request) := {joined.cost}

theorem prove {{img : Image}} (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (entry : At E (site img 0) s) (inp : Input E s xs) (low : E.ret.toNat < 2^55)
    (lr : s.regs.gpr[30] = E.ret) :
    ∃ dst, Run E (cost xs) s dst ∧ Recorded plan E (dataScope s xs) (cost xs) s dst ∧
      dst.regs._PC = E.ret ∧ Done s xs dst := by
  suffices joined : Loop.ReturnedN plan E (dataScope s xs) (cost xs)
      (site img 0) (atSnap s (initial s)) (Done s xs) by
    exact joined s entry (startSnap s)
{indent(joined.proof, '  ')}
"""


def _model_type(x):
    if x.view == "wo":
        return "Nat"
    if x.view == "scalar":
        return f"BitVec {x.bits}"
    return f"List (BitVec {x.bits})"


def domain(a):
    """The type of the author's model and its arguments in a request."""
    ty = f"List (BitVec {a.dst.bits})"
    types = [_model_type(x) for x in a.args]
    values = ["xs.count" if x.view == "wo" else f"xs.{x.field}" for x in a.args]
    return " → ".join([*types, ty]), " ".join(values)


def value_goal(plan):
    """The only obligation of the author, quantified over plain lists and words."""
    a = plan.interface
    count = f"{a.lists[0].field}.length" if a.lists else "count"
    binders = [f"({x.field} : {_model_type(x)})" if x.view != "wo" else
               "(count : Nat)" for x in a.args if x.view != "wo" or not a.lists]
    sizes = "".join(f" {x.field}.length = {count} →" for x in a.lists[1:])
    args = " ".join(count if x.view == "wo" else x.field for x in a.args)
    comma = "," if binders else ""
    given = ["xs.count" if x.view == "wo" else f"xs.{x.field}" for x in a.args if x.view != "wo" or not a.lists]
    given += [f"inp.size{x.index}" for x in a.lists[1:]]
    return (f"∀ {' '.join(binders)}{comma}{sizes} {result_term(plan, '')} = f {args}", " ".join(given))


def emit_reduction(plan, lean_abi):
    """State and close the image theorem with the independently rebuilt shape."""
    a = plan.interface
    if plan != analyze(plan.program, a):
        raise ValueError("stale element-wise plan")
    if lean_abi != a.lean_abi:
        raise ValueError("writable shape disagrees with the loop")
    ty, args = domain(a)
    goal, given = value_goal(plan)
    pointer = f"g[{a.dst.reg}] = MapLoop.dest s ∧ " if a.returns else ""
    keep, use = ("base,", "base,") if a.returns else ("", "")
    return f"""set_option linter.unusedSimpArgs false
namespace MapLoop
{_proof(plan)}
end MapLoop

def abi : Certify.MapShape := {a.lean_abi}

def Spec (img : Image) (shape : Certify.MapShape) (f : {ty}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) (xs : MapLoop.Request),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    MapLoop.Input E s xs → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (MapLoop.cost xs) s dst ∧
      Recorded plan E (MapLoop.dataScope s xs) (MapLoop.cost xs) s dst ∧
      dst.regs._PC = E.ret ∧
      ∃ g V, atState s g s.regs.SP_EL0 none V dst ∧ MapLoop.Same s g ∧ {pointer}
        StoreLoop.WordOutput (initial s).V V (MapLoop.dest s) {a.size} xs.count (f {args})

theorem prove (img : Image) (shape : Certify.MapShape) (f : {ty})
    (fit : shape = abi)
    (value : {goal}) : Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s xs l good det entry inp low lr
  obtain ⟨dst,hRun,hLog,hRet,g,V,snap,saved,{keep}out⟩ := MapLoop.prove l good det entry inp low lr
  refine ⟨dst,hRun,hLog,hRet,g,V,snap,saved,{use}?_⟩
  have eq : MapLoop.result xs = f {args} := value {given}
  rw [← eq]
  exact out
"""
