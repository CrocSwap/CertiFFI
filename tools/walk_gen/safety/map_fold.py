# SPDX-License-Identifier: Apache-2.0
"""Element-wise writes dst[i] := f(dst[i], a[i], b[i], scalars), in either direction.

At the loop head every live register is a setup value plus stride * i. With
count = i + 1 + k all addresses, cursors and counts are identities of BitVec 64
in i, k and the entry registers, so no addressing idiom has its own proof.
The stored value is followed as an expression. map_value turns its low bits into
a term over the declared elements. Lean checks every one of these equations.
"""
from dataclasses import dataclass
from textwrap import indent

from .array_fold import _update
from .compose import Gap, compose
from .loop_join import Arm, emit as join
from .loop_memory import access, effective
from .loop_skeleton import _reg, _walk
from .map_value import Node, constant, element, follow, low
from .scalar import operation
from .transfer import writes_flags

RING = "(try simp only [StoreLoop.lane, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow{}]{})"


@dataclass(frozen=True)
class Value:
    raw: str                     # The 64-bit term that the register holds.
    node: Node | None = None     # Its operations, None for an address or a loop counter.

    def __str__(self):
        return self.raw


@dataclass(frozen=True)
class Head:
    reg: int
    setup: Value
    stride: int

    def raw(self, i):
        if not self.stride:
            return self.setup.raw
        op = "+" if self.stride > 0 else "-"
        return f"{self.setup.raw} {op} BitVec.ofNat 64 ({abs(self.stride)} * {i})"


@dataclass(frozen=True)
class Plan:
    program: object
    interface: object
    down: bool
    heads: tuple
    result: str                  # f in terms of the names below.
    used: frozenset

    @property
    def seen(self):
        return "xs.count - i ≤ j" if self.down else "j < i"

    def head(self, i):
        return [f"g[{h.reg}] = {h.raw(i)}" for h in self.heads]


def _atom(text):
    return f"({text})" if " " in text else text


def _values(state):
    return {r: _atom(v.raw) for r, v in state.items()}


def _entry(a):
    """Entry registers. Only scalars may flow into an element."""
    scalars = {x.reg: x for x in a.scalars}
    return {r: Value(f"s.regs.gpr[{r}]", Node("entry", 64, scalars[r]) if r in scalars else None)
            for r in [x.reg for x in a.args] + [a.bound]}


def _dest(row):
    return row.fields[1] if row.tag in ("addImm", "subImm", "subsImm") else row.fields[-1]


def _transfer(i, row, state):
    """The value of the written register, or None for a pure comparison."""
    t, f = row.tag, row.fields
    if row.flow != "next" or t == "nop":
        return None
    rd = _dest(row)
    if rd == 31:
        return None
    try:
        raw, _ = operation(i, row, "g", _values(state), sp="s.regs.SP_EL0")
    except KeyError as missing:
        raise Gap(i, t, "array map", f"operand X{missing} is not set by the arguments or this visit") from None
    return rd, Value(raw, follow(row, {r: v.node for r, v in state.items()}))


def _setup(p, a, path):
    state = _entry(a)
    for i in path.words[:path.before_ret]:
        row = p.rows[i]
        if i in p.windows or any(s.access for b in p.blocks for s in b.steps if s.word == i):
            raise Gap(i, row.tag, "array map", "memory access outside the loop", paths=(path,))
        if (out := _transfer(i, row, state)):
            state[out[0]] = out[1]
    return state


def _array(a, window):
    """The operand that a window addresses, and whether it counts down."""
    size, wanted = a.size, {x.reg: x for x in (a.dst, *a.sources)}
    if len(window.terms) != 1 or window.terms[0][1] != 1 or window.terms[0][0] not in wanted:
        return None
    view = window.offset, window.count_scale, window.stride
    if view == (0, 0, size):
        return wanted[window.terms[0][0]], False
    if view == (-size, size, -size):
        return wanted[window.terms[0][0]], True
    return None


def _visit(p, a, path, heads):
    """Follow one visit. Return the stored element and the arrays it depends on."""
    state = {h.reg: Value(_atom(h.raw("i")), None if h.stride else h.setup.node) for h in heads}
    zero = False
    stored = None
    down = set()
    for i in path.words[:path.before_ret]:
        row = p.rows[i]

        def need(ok, why):
            if not ok:
                raise Gap(i, row.tag, "array map", why, paths=(path,))
        w = p.windows.get(i)
        if w is None:
            need(not any(s.access for b in p.blocks for s in b.steps if s.word == i),
                 "memory access outside the declared arrays")
            if (out := _transfer(i, row, state)):
                state[out[0]] = out[1]
            continue
        need(w.size == a.size, f"{8 * w.size}-bit access, but the header declares {a.dst.bits}-bit elements")
        found = _array(a, w)
        need(found, "the address is not element i of an array in the header, counted up from the start "
                    "or down from the end")
        array, falling = found
        down.add(falling)
        _, _, rt, _, wb = access(row)
        base, delta = state.get(w.base), wb
        if w.write:
            need(array is a.dst, f"store into the source array at X{array.reg}")
            need(stored is None, "second store in one visit")
            zero = rt == 31
            value = constant(0) if zero else state[rt].node if rt in state else None
            need(value, "the stored register depends on an address, a counter or an earlier visit")
            stored = element(value, a.dst.bits, i, row)
        else:
            need(array is not a.dst or a.dst.view == "rw",
                 "the loop reads the destination, so declare it rwArray")
            need(stored is None or (array is not a.dst and not array.same),
                 "load after the store of this visit")
            need(rt != w.base, "load into its own base register")
            wide = f"e{array.index}" if a.dst.bits == 64 else f"(e{array.index}.setWidth 64)"
            state[rt] = Value(wide, Node("load", 64, array))
        if delta is not None:
            state[w.base] = Value(f"{_atom(base.raw)} + {delta}#64")
    if stored is None:
        raise Gap(path.words[0], p.rows[path.words[0]].tag, "array map", "no store in this visit", paths=(path,))
    if len(down) != 1:
        raise Gap(path.words[0], p.rows[path.words[0]].tag, "array map",
                  "arrays are visited in opposite directions", paths=(path,))
    return stored, down.pop()


def _tests(p, path):
    """Pair each condition with the instruction that set the flags."""
    result, last = {}, None
    for i in path.words[:path.before_ret]:
        row = p.rows[i]
        if row.tag == "condBranch":
            result[i] = last
        elif writes_flags(row):
            last = i
    return result


def analyze(p, a):
    sk = p.skeleton

    def need(ok, why, i=0, path=None):
        if not ok:
            raise Gap(i, p.rows[i].tag, "array map", why, paths=(path,) if path else ())
    need(sk is not None, "expected a loop")
    need(not sk.early, "expected a loop without an early exit", sk.head)
    need(p == compose(p.rows, inputs=p.inputs, count_reg=None if a.end else a.bound), "stale path analysis")
    need(sorted(x.kind for x in p.paths) == ["back", "enter", "exit", "skip"],
         "expected one path for each edge of a counted loop", sk.head)
    need(p.writes <= set(range(18)), "a preserved register is written")
    need(sk.kind in ("countdown", "count-up", "pointer-end") and
         abs(sk.step) == (a.size if sk.kind == "pointer-end" else 1),
         "expected a count that moves by one, or a pointer that moves by one element", sk.head)
    paths = {x.kind: x for x in p.paths}
    states = {kind: _setup(p, a, paths[kind]) for kind in ("enter", "skip")}
    # Registers read by a visit before it writes them, and the returned pointer.
    effects = {s.word: s for b in p.blocks for s in b.steps}
    live = {a.dst.reg} if a.returns else set()
    for kind in ("back", "exit"):
        local = set()
        for i in paths[kind].words[:paths[kind].before_ret]:
            live |= effects[i].reads - local
            local |= effects[i].writes
    live.discard(31)
    after, _ = _walk(p.rows, paths["back"].words)
    heads = []
    for r in sorted(live):
        change = after[r]
        need(change is not None and change[1] == _reg(r)[1],
             f"X{r} carries a value from one visit to the next, so element i depends on more than index i",
             sk.head, paths["back"])
        need(r in states["enter"], f"X{r} is read before it is set", sk.head)
        heads.append(Head(r, states["enter"][r], change[0]))
    if a.returns:
        need(next(h for h in heads if h.reg == a.dst.reg) == Head(a.dst.reg, _entry(a)[a.dst.reg], 0)
             and states["skip"][a.dst.reg] == _entry(a)[a.dst.reg],
             f"X{a.dst.reg} does not keep the original destination, so declare returns void", sk.head)
    seen = [_visit(p, a, paths[k], heads) for k in ("back", "exit")]
    need(seen[0] == seen[1], "the last visit stores a different value", sk.head)
    (text, used), down = seen[0]
    need(a.dst.view == "wo" or a.dst.index in used,
         "the original destination never reaches the result, so declare it woArray", sk.head)
    for x in a.sources:
        need(x.index in used, f"the source at X{x.reg} never reaches the result, so remove it from the header", sk.head)
    for path in p.paths:
        for i, producer in _tests(p, path).items():
            row, tag = p.rows[i], p.rows[i].fields[-1]
            src = p.rows[producer] if producer is not None else None
            full = src and (src.tag == "subsImm" and src.fields[0] or
                            src.tag == "subsShift" and src.fields[:2] == (1, 0) and src.fields[3] == 0
                            and src.fields[-1] == 31)
            need(full and (tag in (0, 1) or tag in (2, 3) and src.tag == "subsShift"),
                 "expected a 64-bit equality or unsigned bound test of the loop", i, path)
            if tag in (2, 3) and path.kind in ("back", "exit"):
                cursor = next((h for h in heads if h.reg == sk.counter), None)
                need(src.fields[4] == sk.counter and cursor and
                     (sk.kind == "count-up" or p.inputs and _array(a, next(
                         w for w in p.windows.values() if w.base == sk.counter))[0] is a.dst),
                     "an ordered end test needs the counter or the destination cursor on the left", i, path)
    return Plan(p, a, down, tuple(heads), text, used)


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
    pair = text.replace(f"e{y.index}", "p.1").replace(f"e{z.index}", "p.2")
    return f"List.zipWith (fun e{x.index} p => {pair}) {names[0]} ({names[1]}.zip {names[2]})"


def _types(plan):
    a, w = plan.interface, plan.interface.size
    ty = f"BitVec {a.dst.bits}"
    fields = "\n".join([f"  {x.field} : List ({ty})" for x in a.lists] +
                       [f"  {x.field} : BitVec {x.bits}" for x in a.scalars])
    if a.lists:
        count = f"\nabbrev Request.count (xs : Request) := xs.{a.lists[0].field}.length"
    else:
        count, fields = "", "  count : Nat\n" + fields
    roots = "\n".join(f"abbrev source{x.index} (s : State) := s.regs.gpr[{x.reg}]" for x in a.sources)
    spans = " ∨ ".join(f"q = StoreLoop.lane ({root} s) {w} j + BitVec.ofNat 64 m" for root in
                       ["dest"] + [f"source{x.index}" for x in a.sources])
    facts = [f"bound : s.regs.gpr[{a.bound}] = dest s + BitVec.ofNat 64 ({w} * xs.count)" if a.end else
             f"len : s.regs.gpr[{a.bound}].toNat = xs.count",
             f"low : (dest s).toNat + {w} * xs.count ≤ 2^55",
             f"aligned : (dest s).toNat % {w} = 0"]
    facts += [f"size{x.index} : xs.{x.field}.length = xs.count" for x in a.lists[1:]]
    if a.dst.view == "rw":
        facts.append(f"cells : StoreLoop.Words (initial s).V (dest s) {w} xs.{a.dst.field}")
    for x in a.sources:
        rule = "StoreLoop.ApartOrSame ({}) ({}) ({})" if x.same else "Versions.Apart ({0}) ({2}) ({1}) ({2})"
        facts += [f"sep{x.index} : " + rule.format("dest s", f"source{x.index} s", f"{w} * xs.count"),
                  f"aligned{x.index} : (source{x.index} s).toNat % {w} = 0",
                  f"read{x.index} : ∀ i < xs.count, ReadOK s (initial s).V (StoreLoop.lane (source{x.index} s) {w} i) {w}"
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
  ∃ j < xs.count, ∃ m < {w}, {spans}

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

    def __init__(self, plan, path):
        self.plan, self.path, self.p, self.a = plan, path, plan.program, plan.interface
        self.body = path.kind in ("back", "exit")
        self.names, self.lines, self.loads = ["origin"], [], []
        self.prev, self.before, self.stored = "t", {}, False
        self.left = {"skip": "0", "enter": "xs.count", "exit": "0", "back": "k"}[path.kind]
        self.count = {"skip": "0", "enter": "xs.count", "exit": "(i+1+0)", "back": "(i+1+k)"}[path.kind]
        self.state = ({h.reg: Value(_atom(h.raw("i")), None if h.stride else h.setup.node) for h in plan.heads}
                      if self.body else _entry(self.a))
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

    def ring(self, *rewrites, extra=""):
        rewrite = ", ".join(rewrites)
        return f"rw [{rewrite}] <;> {RING.format(', cnt' + extra, '')} <;> grind" if rewrites else (
            f"{RING.format(', cnt' + extra, '')} <;> grind")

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

    def access(self, j, nxt):
        a, row = self.a, self.p.rows[j]
        w = self.p.windows[j]
        array, _ = _array(a, w)
        own = array is a.dst
        root = "dest s" if own else f"source{array.index} s"
        g, size = f"{self.prev}.g", a.size
        address, loc = effective(row, self.prev), f"StoreLoop.lane ({root}) {size} {self.index}"
        base = self.read(w.base, f"base{j}")
        self.add(f"have loc{j} : {address} = {loc} := by")
        if w.index is None:
            tail = "" if access(row)[4] is not None else " + 0#64"
            self.add(f"  change {g}[{w.base}]{tail} = _", f"  {self.ring(base)}")
        else:
            self.lines.pop()
            index = self.read(w.index, f"index{j}")
            self.add(f"have loc{j} : {address} = {loc} := by")
            scaled = row.tag not in ("ldrbReg", "strbReg")
            shift = (size.bit_length() - 1) if scaled and row.fields[-3] else 0
            if scaled:
                self.add(f"  have offset : regOffsetG {w.index} {row.fields[-4]} {shift} {g} = {g}[{w.index}] <<< ({shift} : Nat) :=",
                         "    CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx",
                         f"      {w.index} {shift} (by decide) (KitL1.onGpr {g})",
                         "  rw [offset]", f"  change {g}[{w.base}] + _ = _")
            else:
                self.add(f"  change {g}[{w.base}] + {g}[{w.index}] = _")
            self.add(f"  {self.ring(base, index)}")
        aligned = "inp.aligned" if own else f"inp.aligned{array.index}"
        choice = [x.index for x in a.sources]
        side = "rfl"
        order = [0, *choice]
        at = order.index(0 if own else array.index)
        if len(order) > 1:
            side = "(" + "Or.inr (" * at + ("Or.inl rfl" if at + 1 < len(order) else "rfl") + ")" * at + ")"
        if not own:
            self.add(f"have rd{j} := inp.read{array.index} {self.index} here")
        low = "wr.access.low" if own else f"rd{j}.low"
        self.add(f"have span{j} : SpanAt (dataScope s xs) {address} {size} {size} := by", f"  rw [loc{j}]",
                 f"  refine ⟨{low}, StoreLoop.lane_aligned _ _ (by decide) {aligned}, ?_⟩",
                 f"  intro m hm; exact ⟨{self.index}, here, m, hm, {side}⟩")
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

    def unequal(self, left, right, step):
        """Two terms that differ by a positive multiple of the stride."""
        left_, right_ = f"left{self.j}", f"right{self.j}"
        return [f"  have differ : {left} ≠ {right} := by", "    intro same", f"    rw [{left_}, {right_}] at same",
                f"    have zero : BitVec.ofNat 64 ({step} * {self.left}) = 0#64 := by",
                f"      {RING.format(', cnt', ' at same ⊢')} <;> grind",
                "    have size := congrArg BitVec.toNat zero",
                "    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at size", "    omega"]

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
                     f"    {self.ring(value)}",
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
        flag = ("eqFlag", "neFlag", "hsFlag", "loFlag")[tag]
        g = f"{src}.g"
        self.add(f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds {tag}#4 fl = {truth} := by")
        mark = len(self.lines)
        if p.rows[i].tag == "subsImm":
            fields = "⟨" + ",".join(map(str, f)) + "⟩"
            rn, right = f[2], f"{f[3] << 12 * f[4]}#64"
            regs = f"(snapRegs (site img {i}) {g} {src}.sp 0#4)"
            self.add(f"  refine ⟨(KitL1.addSubImmU true {fields} {regs}).2, rfl, ?_⟩")
            self.read(rn, f"left{j}", src, names, state)
            self.add(f"have right{j} : {right} = {right} := rfl")
            rule = f"Counter.subsImm64 {fields} {regs} rfl"
        else:
            rm, rn = f[2], f[4]
            right = f"{g}[{rm}]"
            self.add(f"  refine ⟨(AddSubShift.result true true ⟨1,0,{rm},0,{rn},31⟩ (KitL1.onGpr {g})).2, rfl, ?_⟩")
            self.read(rn, f"left{j}", src, names, state)
            self.read(rm, f"right{j}", src, names, state)
            rule = f"Loop.cmpZero {g} {rm} {rn} (by decide) (by decide)"
            if tag in (2, 3):
                index = "(i+1)" if self.body else "0"
                pointer = p.skeleton.kind == "pointer-end"
                root, size = ("(dest s)", self.a.size) if pointer else ("0#64", 1)
                self.add(f"have now : {g}[{rn}] = {root} + BitVec.ofNat 64 ({size} * {index}) := by",
                         f"  {self.ring(f'left{j}')}",
                         f"have limit : {right} = {root} + BitVec.ofNat 64 ({size} * xs.count) := by",
                         f"  {self.ring(f'right{j}', extra=', total')}",
                         f"have ordered : {g}[{rn}].toNat ≤ {right}.toNat := by", "  rw [now, limit]",
                         f"  exact Loop.cursorLe {root} {size} (by omega) (by "
                         + ("exact inp.low" if pointer else "change 0 + _ ≤ _; omega") + ")")
                rule = f"Loop.cmpOrdered {g} {rm} {rn} (by decide) (by decide) ordered"
        self.lines[mark+1:] = ["  " + x for x in self.lines[mark+1:]]
        left = f"{g}[{rn}]"
        self.add(f"  have test := Loop.{flag} ({rule})",
                 f"  change _ = {'!' if tag & 1 else ''}({left} == {right}) at test")
        if done:
            self.add(f"  have equal : {left} = {right} := by", f"    rw [left{j}, right{j}] <;> "
                     f"{RING.format(', cnt', '')} <;> grind", f"  have answer : ({left} == {right}) = true := beq_iff_eq.mpr equal")
        else:
            self.add(*self.unequal(left, right, step), f"  have answer : ({left} == {right}) = false := beq_false_of_ne differ")
        self.add("  rw [test, answer] <;> rfl")

    def run(self, lemma, actual):
        p, a, path = self.p, self.a, self.path
        ns = f"path{p.paths.index(path)}"
        self.start()
        for j in path.words[:path.before_ret]:
            row, nxt = p.rows[j], f"v{j}"
            w = p.windows.get(j)
            if w:
                self.access(j, nxt)
            elif row.flow == "branch":
                self.guard(j)
            self.before[j] = (self.prev, tuple(self.names), dict(self.state))
            self.add(f"let {nxt} := {ns}.after{j} img t{''.join(' ' + x for x in self.loads)}")
            if w and w.write:
                self.store(j, nxt)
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
                    array, _ = _array(a, w)
                    wide = f"e{array.index}" if a.dst.bits == 64 else f"(e{array.index}.setWidth 64)"
                    self.state[rt] = Value(wide, Node("load", 64, array))
                if wb is not None:
                    self.state[w.base] = Value(f"{_atom(self.state[w.base].raw)} + {wb}#64")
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
                self.add(f"  rw [{name}] <;> {RING.format('', '')} <;> grind")
            else:
                self.add(f"  rw [{name}, Nat.mul_zero, "
                         f"{'BitVec.add_zero' if h.stride > 0 else 'BitVec.sub_zero'}]")
            nexts.append(f"keep{h.reg}")
        self.add(f"obtain ⟨v,r,stop,h,log⟩ := {call} u start snap",
                 f"exact ⟨v,r,stop,⟨{prev}.g,{prev}.V,{snap},saved,{memory},{','.join(nexts)}⟩,log⟩")
        return "\n".join(self.lines)


def _proof(plan):
    p = plan.program

    def choose(kind, _):
        path, = (x for x in p.paths if x.kind == kind)
        edge = {"skip": "hzero", "enter": "hpos"}.get(kind, "hi")

        def arm(lemma, actual):
            return f"have edge := {edge}\n" + _Walk(plan, path).run(lemma, actual)
        return Arm(p.paths.index(path), arm)
    joined = join(p, "Head s xs", "xs.count", choose, "Done s xs")
    return _types(plan) + f"""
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


def domain(a):
    """The type of the author's model and its arguments in a request."""
    ty = f"List (BitVec {a.dst.bits})"
    types = ["Nat" if x.view == "wo" else f"BitVec {x.bits}" if x.view == "scalar" else ty for x in a.args]
    values = ["xs.count" if x.view == "wo" else f"xs.{x.field}" for x in a.args]
    return " → ".join([*types, ty]), " ".join(values)


def value_goal(plan):
    """The only obligation of the author, quantified over plain lists and words."""
    a = plan.interface
    ty = f"List (BitVec {a.dst.bits})"
    count = f"{a.lists[0].field}.length" if a.lists else "count"
    binders = [f"({x.field} : {f'BitVec {x.bits}' if x.view == 'scalar' else ty})" if x.view != "wo" else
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
