# SPDX-License-Identifier: Apache-2.0
"""Project a consumed-prefix invariant from composed, recorded paths.

The control and memory facts come from compose.  A candidate recurrence
only selects equations to prove against the actual path snapshots.
"""
from dataclasses import dataclass, replace
from textwrap import indent

from .compose import Gap, compose
from .exit_value import LIMIT
from . import bitfield_value, compare_value, loop_condition
from .transfer import writes_flags
from .loop_paths import zero_registers
from .loop_join import Arm, Split, select
from .loop_memory import EXTENDS, EXTENDS_FOLD, SIGNED, SIGNED_POST, access, effective, loaded
from .loop_stop import REVERSED_ORDER
from .record_spec import RecordInterface
from .scalar import operation
from .scalar_value import mask_value
from .terminal import emit_exit
from .typed_spec import InputCost


@dataclass(frozen=True)
class Value:
    # Keep the machine order when another instruction reads this value.
    # At an edge only, an explicit lemma can orient a commutative fold.
    expr: str
    canonical: str | None = None
    commute: str | None = None
    field: int | None = None

    def apply(self, acc, element):
        return (self.canonical or self.expr).format(acc=acc, d=element)


ACC = Value("{acc}")


@dataclass(frozen=True)
class View:
    stride: int
    bias: int = 0
    selector: int | None = None
    tag: int | None = None
    index_origin: int = 0
    parameters: tuple[int, ...] = ()
    # Registers that no visit changes, with their value: arguments, constants and
    # whatever is computed from these before the loop.
    kept: tuple[tuple[int, str], ...] = ()

    @property
    def record(self):
        return self.selector is not None

    @property
    def element_type(self):
        return "Record" if self.record else f"BitVec {8 * self.stride}"

    @property
    def domain(self):
        return "List Record" if self.record else f"List ({self.element_type})"

    def test(self, item):
        return f"{item}.f{self.tag} == key" if self.record else f"{item}.toNat == 0"

    def predicate(self):
        return f"(fun a : {self.element_type} => {self.test('a')})"


@dataclass(frozen=True)
class Plan:
    program: object
    interface: object
    paths: dict
    accumulator: int
    cursor: int
    values: dict
    joins: dict
    steps: str | InputCost
    view: View
    comparisons: dict
    empty_count: bool = False
    indexed: bool = False
    seed: int = 0

    @property
    def early(self):
        return bool(self.program.skeleton.early)

    def update(self, acc, element):
        def result(key):
            return self.values["back", key].apply(acc, element)
        if self.early:
            return result(False)
        if ("back", None) in self.values:
            return result(None)
        return f"if {self.view.test(element)} then {result(True)} else {result(False)}"


def _need(p, i, ok, what, *, path=None):
    if not ok:
        raise Gap(i, p.rows[i].tag, "array fold", what, paths=(path,) if path else ())


def _decrements(p, row):
    sk = p.skeleton
    return (sk.kind == "countdown" and p.rows[sk.test].tag == "cbnz"
            and row.tag == "subImm" and row.fields == (1, sk.counter, sk.counter, 1, 0))


def _constant(row, g):
    """The value of a constant set by MOVN, a bit mask, or MOVK over a known half."""
    t, f = row.tag, row.fields
    if t == "movn":
        sf, hw, imm, _ = f
        return (imm << 16 * hw) ^ ((1 << (64 if sf else 32)) - 1)
    if t == "orrImm" and f[4] == 31:
        return mask_value(*f[:4])
    if t == "movk" and type(g.get(f[-1])) is int:
        sf, hw, imm, rd = f
        return g[rd] % (1 << (64 if sf else 32)) & ~(0xffff << 16 * hw) | imm << 16 * hw
    return None


def _effects(p, path, start, view, comparisons):
    try:
        return _propagate(p, path, start, view, comparisons)
    except Gap as gap:
        raise gap.on_paths((path,)) from gap


def _propagate(p, path, start, view, comparisons):
    """Propagate word identities through dataflow, independently of order."""
    width = view.stride
    element = Value("{d}" if width == 8 else "({d}.setWidth 64)")
    g = dict(start)
    flags = None

    def data():
        return {reg: f"({v.expr})" if " " in v.expr else v.expr
                for reg, v in g.items() if isinstance(v, Value)}
    condition = field = None
    edges = dict(path.edges)
    for i in path.words[:path.before_ret]:
        r = p.rows[i]
        t, f = r.tag, r.fields
        if t == "nop":
            continue
        if writes_flags(r):
            flags = None
        if t == "jump":
            flags = None
            continue
        if _decrements(p, r):
            _need(p, i, g.get(f[2]) == "count", "expected the incoming loop count")
            g[f[1]] = "remaining"
        elif t == "cbnz":
            _need(p, i, i == p.skeleton.test and f[0] and g.get(f[-1]) == "remaining"
                  and (edges[i] == r.targets[0]) == (path.kind == "back"),
                  "expected nonzero remaining count on the back edge")
            flags = None
        elif t == "cbz":
            taken = edges[i] == r.targets[0]
            if i == p.skeleton.guard:
                _need(p, i, f[0] and g.get(f[-1]) == "length" and taken == (path.kind == "skip"),
                      "expected zero-length test on the declared count")
            else:
                _need(p, i, f[0] and condition is None and g.get(f[-1]) == element,
                      "need a single zero test of the loaded element")
                condition = taken
            flags = None
        elif t == "condBranch" and isinstance(flags, Value):
            _need(p, i, condition is None and f[-1] in (0, 1), "ambiguous field condition")
            condition = (edges[i] == r.targets[0]) != bool(f[-1])
            field, flags = flags.field, None
        elif (t in loop_condition.DATA and i not in (p.skeleton.comparison, p.skeleton.guard)
              and not view.record and not loop_condition.uses_sp(r)
              and all(reg == 31 or isinstance(g.get(reg), Value) for reg in loop_condition.operands(r))
              and (loop_condition.discards(r) or t != "subsImm")):
            # Both operands are data. The flags compare them, independently of the loop count.
            values = data()
            flags = compare_value.producer(i, r, values)
            if not loop_condition.discards(r):
                g[f[1] if t == "addsImm" else f[-1]] = Value(operation(i, r, "g", values)[0])
        elif t == "condBranch":
            zero = path.kind in ("skip", "exit")
            tag = f[-1]
            canonical = REVERSED_ORDER.get(tag, tag)
            _need(p, i, flags in ("remaining", "equal", "ordered", "reversed") and
                  (tag in (0, 1) or flags == "ordered" and tag in (2, 3)
                   or flags == "reversed" and tag in REVERSED_ORDER) and
                  (edges[i] == r.targets[0]) == (zero != bool(canonical & 1)),
                  "unproved loop continuation test")
        elif t == "subsShift" and f[:2] == (0, 0) and f[3] == 0 and f[-1] == 31:
            other = f[4] if f[2] == view.selector else f[2]
            value = g.get(other)
            _need(p, i, view.record and view.selector in (f[2], f[4]) and g.get(view.selector) == "key"
                  and isinstance(value, Value) and value.field is not None,
                  "expected a loaded field and declared selector")
            flags = value
        elif t == "subsShift" and f[:2] == (1, 0) and f[3] == 0 and f[-1] == 31:
            pair = {g.get(f[4]), g.get(f[2])}
            expected = ({"pointer", "limit"} if path.kind in ("enter", "skip") else
                        {"advanced", "limit"} if p.skeleton.kind == "pointer-end" else
                        {"index" if view.index_origin else "next", "length"})
            _need(p, i, pair == expected, "unproved comparison operands")
            # A guard can read the original pointer while the latch reads a copy.
            # Bind each comparison before subsequent moves can change either input.
            limit_on_right = g[f[2]] in ("limit", "length")
            comparisons[path.words, i] = (f[4], f[2]) if limit_on_right else (f[2], f[4])
            ordered = (p.skeleton.kind == "pointer-end" and g.get(f[2]) == "limit" or
                       p.skeleton.kind == "count-up" and g.get(f[2]) == "length")
            flags = "ordered" if ordered else "reversed" if p.skeleton.kind == "pointer-end" else "equal"
        elif t == "addShift" and f[:2] == (1, 0) and 1 << f[3] == width and g.get(f[4]) == "pointer":
            _need(p, i, g.get(f[2]) == "length",
                  "expected end of the declared word span")
            g[f[-1]] = "limit"
        elif t == "orr" and f[1] == 0 and f[3:5] == (0, 31) and (f[0] or f[2] == 31):
            g[f[-1]] = 0 if f[2] == 31 else g.get(f[2])
        elif t == "movz" and (path.kind in ("skip", "enter") or f[1:3] == (0, 0)):
            # Compare reached X-register values, including zero extension of W.
            # _update proves each assignment using the scalar reduction.
            sf, hw, imm, rd = f
            _need(p, i, hw < (4 if sf else 2), "invalid wide move shift")
            g[rd] = imm << (16 * hw)
        elif path.kind in ("skip", "enter") and (constant := _constant(r, g)) is not None:
            g[f[-1]] = constant
        elif i in p.windows and view.record:
            w = p.windows[i]
            _, size, _, off, wb = access(r)
            _need(p, i, g.get(w.base) == "cursor" and wb is None and w.base != f[-1]
                  and w.offset == view.bias + off, "unproved field address")
            projection = "{d}.f" + str(w.offset)
            if size != 8:
                projection = f"({projection}.setWidth 64)"
            g[f[-1]] = Value(projection, field=w.offset if size == 4 else None)
        elif i in p.windows:
            w = p.windows[i]
            _need(p, i, g.get(w.base) == "cursor" and not w.write and
                  (w.size, w.align, w.stride, w.offset, w.count_scale) == (width, width, width, 0, 0)
                  and w.base != f[-1],
                  "expected the next aligned word of the declared array")
            _, size, _, off, wb = access(r)
            if w.index is not None:
                _need(p, i, t == "ldrReg" and f[-4:-2] == (3, 1) and size == width
                      and g.get(w.index) == "index" and wb is None and off is None,
                      "expected a full-width index scaled by the element width")
            else:
                _need(p, i, size == width and off == 0, "unproved effective address")
            g[f[-1]] = Value(loaded(r, "{d}")[0])
            if wb is not None:
                _need(p, i, wb == width, "unproved load writeback")
                g[w.base] = "advanced"
        elif (t == "addImm" and f[0] and f[3:] == (view.bias, 0)
              and g.get(f[2]) == "pointer"):
            g[f[1]] = "biased" if view.bias else "pointer"
        elif t == "addImm" and f[0] and f[3:] == (width, 0) and g.get(f[2]) == "cursor":
            g[f[1]] = "advanced"
        elif t == "addImm" and f[0] and f[3:] == (1, 0) and g.get(f[2]) == "index":
            g[f[1]] = "next"
        elif t in compare_value.SELECTS:
            _need(p, i, isinstance(flags, compare_value.Flags)
                  and flags.word == loop_condition.producer(p.rows, path, i),
                  "unsupported select condition or missing comparison")
            rm, rn, rd = f[1], f[3], f[4]
            _need(p, i, all(reg == 31 or isinstance(g.get(reg), Value) for reg in (rn, rm)),
                  "unknown select operands")
            if rd != 31:
                g[rd] = Value("(" + compare_value.use(i, r, data(), flags).expr + ")")
        elif t == "subsImm" and i == p.skeleton.comparison and f[0] and f[3:] == (1, 0) and g.get(f[2]) == "count":
            flags = g[f[1]] = "remaining"
        else:
            _need(p, i, not writes_flags(r) and r.tag not in ("adc", "sbc"),
                  "unproved NZCV transfer in fold")
            values = data()
            # The value of a loop is one term without shared parts. Each further REV16 would make it 4 or 8 times as long.
            _need(p, i, t != "rev16" or bitfield_value.REV16_END not in values.get(f[1], ""),
                  "a second REV16 on the same value is not supported in a loop")
            try:
                expr, _ = operation(i, r, "g", values)
            except KeyError as missing:
                raise Gap(i, t, "array fold", f"unresolved fold operand {missing}") from None
            rd = f[1] if t in ("addImm", "subImm") else f[-1]
            commutes = {"addShift": "BitVec.add_comm", "eorShift": "BitVec.xor_comm"}
            if t in commutes and f[3] == 0 and g.get(f[4]) == element and g.get(f[2]) == ACC:
                ordered = {f[4]: values[f[2]], f[2]: values[f[4]]}
                canonical, _ = operation(i, r, "g", ordered)
                g[rd] = Value(expr, canonical, commutes[t])
            else:
                g[rd] = Value(expr)
    return g, condition, field


def _cost(expr):
    return f"(fun {'_' if expr.isdecimal() else 'i'} => {expr})"


def _select(p, paths, kind, view, reached=None):
    """Cost and proof use the same arm indices, including the stopping RET."""
    arms = {}
    for (k, guard), path in paths.items():
        if k != kind:
            continue
        index = p.paths.index(path)
        args = " low lr" if path.returns else ""
        if kind in ("back", "exit"):
            args += " i edge acc"
            if guard is not None:
                args += " datum"
        else:
            args += " edge"
        proof = f"exact foldPath{index} l good det inp{args}"
        if guard is not None:
            truth = str(guard).lower()
            seen = f"({view.test('xs[i]')}) = {truth}"
            if kind == "exit" or not p.skeleton.early:
                branch = "hsel" if guard else "Bool.eq_false_iff.mpr hsel"
                if not p.skeleton.early:
                    extra = "" if guard else ", Bool.false_eq_true"
                    proof = f"simp only [datum{extra}, ↓reduceIte]\n" + proof
                proof = (f"simp only [Loop.testAt, dite_eq_left hi] at hsel\n"
                         f"have datum : {seen} := {branch}\n" + proof)

            if reached is not None and guard != reached:
                proof = "simp [Loop.testAt, hi, datum] at hsel"
        arms[guard] = Arm(index, proof)
    if len(arms) == 1:
        tree = next(iter(arms.values()))
    else:
        tree = Split(f"Loop.testAt {view.predicate()} xs i = true", arms[True], arms[False])
    return select(p, kind, tree)


def analyze(program, interface):
    """Check reaching values for every arm of the consumed-prefix recurrence."""
    p, a = program, interface
    records = isinstance(a, RecordInterface)
    end = not records and a.end
    stride = a.stride if records else a.width
    sk = p.skeleton
    _need(p, 0, a.length is not None and sk is not None, "need an array and a loop")
    entries = {edge.kind: edge for edge in p.paths if edge.kind in ("skip", "enter")}
    _need(p, sk.head, {e.kind for e in p.paths} == {"skip", "enter", "back", "exit"}
          and sum(e.kind in entries for e in p.paths) == 2, "need each counted edge")
    _need(p, 0, p == compose(p.rows, inputs=p.inputs, count_reg=None if end else a.length),
          "stale path or access analysis")
    _need(p, sk.head, all(0 <= r < 18 for r in p.writes), "unproved preserved register")
    bias = set()
    for path in p.paths:
        reads = [i for i in path.words if i in p.windows]
        body = path.kind in ("back", "exit")
        _need(p, path.words[0], bool(reads) == body and (records or len(reads) <= 1),
              "body paths must read the input and entry paths must not", path=path)
        for i in reads:
            w = p.windows[i]
            if records:
                _, size, _, off, wb = access(p.rows[i])
                _need(p, i, (w.offset, size) in a.fields and not w.write and w.index is None
                      and w.stride == stride and w.count_scale == 0 and w.align == w.size == size
                      and wb is None and off is not None, "undeclared record access", path=path)
                bias.add(w.offset - off)
            else:
                _need(p, i, w.size == stride, "read does not match declared element width", path=path)
            _need(p, i, w.terms == ((a.input, 1),), "wrong input pointer", path=path)
    expected = {"countdown": -1, "pointer-end": stride, "count-up": 1}
    _need(p, sk.head, sk.step == expected.get(sk.kind), "unknown loop advance")
    _need(p, sk.guard, not end or sk.kind == "pointer-end", "expected a pointer end test")
    initial = {a.input: "pointer", a.length: "limit" if end else "length"}
    parameters = () if records else a.parameters
    _need(p, sk.head, not parameters or not sk.early and set(parameters).isdisjoint(p.writes),
          "word parameters require a full traversal and unchanged scalar registers")
    view = View(stride, parameters=parameters)
    args = {r: Value(f"s.regs.gpr[{r}]") for r in parameters}
    initial.update(args)
    if records:
        _need(p, sk.head, len(bias) == 1 and min(bias) >= 0
              and (sk.kind != "pointer-end" or min(bias) == 0)
              and not sk.early and a.selector not in p.writes, "unstable record cursor or selector")
        view = View(stride, min(bias), a.selector)
        initial[a.selector] = "key"
    comparisons = {}
    seed, _, _ = _effects(p, entries["enter"], initial, view, comparisons)
    skip, _, _ = _effects(p, entries["skip"], initial, view, comparisons)
    # Only the guarded empty path can reuse the count as the zero seed.
    # A copied pointer, an endpoint, or a count overwritten en route is insufficient.
    empty_count = (not end and skip.get(a.result) == "length" and
                   a.result in zero_registers(p.rows, entries["skip"]))
    cursor = next(iter(p.windows.values())).base
    indexed = any(w.index is not None for w in p.windows.values())
    if indexed:
        _need(p, sk.head, not records and sk.kind == "count-up" and
              all(w.base == cursor and w.index == sk.counter for w in p.windows.values()),
              "expected a fixed array base and the live loop index")
    _need(p, sk.head, seed.get(cursor) == ("biased" if view.bias else "pointer"),
          "unproved initial cursor", path=entries["enter"])
    # Identify the live accumulator independently of the bypass value.
    live, written, body_reads = set(), set(), set()
    effects = {s.word: s for b in p.blocks for s in b.steps}
    for path in p.paths:
        if path.kind not in ("back", "exit"):
            continue
        local, reads = set(), set()
        for i in path.words:
            reads.update(effects[i].reads - local)
            local.update(effects[i].writes)
        body_reads.update(reads)
        if path.kind == "back":
            live.update(reads)
            written.update(local)
    accumulators = [r for r in live & written if r != sk.counter and isinstance(seed.get(r), int)]
    _need(p, sk.head, len(accumulators) == 1, "no unique literal-initialized loop-carried value",
          path=entries["enter"])
    acc, = accumulators
    literal = seed[acc]
    expected = str(literal) if literal else "zero"
    _need(p, sk.guard, (0 if empty_count else skip.get(a.result)) == literal,
          f"could not establish that X{a.result} equals the {expected} fold seed on the empty path",
          path=entries["skip"])
    incoming = {cursor: "cursor", acc: ACC, **args}
    if records:
        incoming[a.selector] = "key"
    if sk.kind == "countdown":
        _need(p, sk.guard, seed.get(sk.counter) == "length", "unknown count origin")
        incoming[sk.counter] = "count"
        advance = {sk.counter: "remaining"}
    elif sk.kind == "pointer-end":
        _need(p, sk.guard, sk.counter == cursor and seed.get(sk.bound) == "limit",
              "unknown end pointer")
        incoming[sk.bound] = "limit"
        advance = {sk.bound: "limit"}
    else:
        if records and seed.get(sk.counter) == 1:
            view = replace(view, index_origin=1)
        _need(p, sk.guard, seed.get(sk.counter) == view.index_origin and seed.get(sk.bound) == "length",
              "unknown index or limit")
        incoming.update({sk.counter: "index", sk.bound: "length"})
        advance = {sk.counter: "next", sk.bound: "length"}
    kept = {r: v for r, v in ((r, seed.get(r)) for r in body_reads - written - incoming.keys())
            if type(v) is int or isinstance(v, Value)}
    kept = {r: v if isinstance(v, Value) else Value(f"{v}#64") for r, v in sorted(kept.items())}
    incoming.update(kept)
    view = replace(view, kept=tuple((r, v.expr) for r, v in {**args, **kept}.items()))
    paths = {(kind, None): edge for kind, edge in entries.items()}
    values = {}
    for path in p.paths:
        if path.kind in entries:
            continue
        g, guard, field = _effects(p, path, incoming, view, comparisons)
        if records:
            _need(p, sk.head, field is not None and view.tag in (None, field),
                  "inconsistent record field selection", path=path)
            view = replace(view, tag=field)
        key = (path.kind, guard)
        _need(p, sk.head, key not in paths, "ambiguous loop guards", path=path)
        early = bool(set(sk.early).intersection(path.edges))
        if sk.early:
            _need(p, sk.head, guard is early, "early return must stop on a zero element", path=path)
        value = g.get(a.result if path.returns else acc)
        _need(p, sk.head, isinstance(value, Value), "unproved accumulator value", path=path)
        if not path.returns:
            _need(p, sk.test, g.get(cursor) == ("cursor" if indexed else "advanced")
                  and advance.items() <= g.items(),
                  "unproved back edge advance", path=path)
        paths[key], values[key] = path, value
    guards = {x for kind, x in paths if kind == "back"}
    _need(p, sk.test, guards == ({False} if sk.early else {None}) or
          (not sk.early and guards == {True, False}), "incomplete coverage of back edges")
    expected = guards | ({True} if sk.early else set())
    _need(p, sk.test, {x for k, x in paths if k == "exit"} == expected and
          all(values["back", x].apply("acc", "d") == values["exit", x].apply("acc", "d")
              for x in guards),
          "the tool cannot show that the function returns the running result itself after the last visit. A calculation "
          f"after the loop, such as return r & 0xffff, is not supported. If there is none, {LIMIT}")
    _need(p, sk.head, any("{d}" in values["back", x].expr for x in guards),
          "the tool cannot show that the running result depends on the element. This can also happen if the code uses "
          f"the element only in a test. If the result does depend on it, {LIMIT}")
    joins = {kind: _select(p, paths, kind, view) for kind in ("skip", "enter", "back", "exit")}
    k, e, b, z = (j.cost for j in joins.values())
    costs = f"Loop.returnCost {k} {e} {_cost(b)} {_cost(z)}"
    if guards == {None}:
        steps = f"{costs} n"
    else:
        visits = f"(Loop.visits {view.predicate()} xs)" if sk.early else "xs.length"
        steps = InputCost(f"{costs} {visits}")
    return Plan(p, a, paths, acc, cursor, values, joins, steps, view, comparisons, empty_count, indexed, literal)


def _update(r, i, prev, nxt, data="d", *, decrement=False, signed=False):
    """An equality for one register file, checked against pathN.after<i>.

    With `signed`, a load that extends the sign and advances the pointer is accepted.
    Only the array fold sets it. Its other users still refuse such loads.
    """
    t, f = r.tag, r.fields
    g = f"{prev}.g"
    if r.flow != "next" or t == "nop":
        value, proof = g, "rfl"
    elif loop_condition.discards(r):
        return f"""have eq{i} : {nxt}.g = {g} := by
  change {g}.setIfInBounds 31 _ = _
  exact Vector.setIfInBounds_eq_of_size_le (by decide)"""
    elif t.startswith("ld"):
        rn, size, rt, _, wb = access(r)
        if t in SIGNED and not (signed and t in SIGNED_POST):
            raise Gap(i, t, "load", f"the code {EXTENDS_FOLD if signed else EXTENDS}")
        def load(z):
            put = f"{g}.setIfInBounds {rt} {z}"
            if wb is not None:
                return f"({put}).setIfInBounds {rn} ({g}[{rn}] + {wb}#64)"
            return put
        z, lemma = loaded(r, data)
        value = load(z)
        proof = f"congrArg (fun z => {load('z')}) ({lemma})"
    else:
        rd = f[1] if t in ("addImm", "subImm", "addsImm", "subsImm") else f[-1]
        if t == "subsImm" or decrement:
            rhs, lemma = "(BitVec.ofNat 64 (xs.length - (i+1)))", "dec"
        else:
            rhs, lemma = operation(i, r, g, {j: f"{g}[{j}]" for j in range(31)}, sp=f"{prev}.sp")
            rhs = f"({rhs})"
        value = f"{g}.setIfInBounds {rd} {rhs}"
        proof = f"congrArg (fun v => {g}.setIfInBounds {rd} v) ({lemma})"
    return f"have eq{i} : {nxt}.g = {value} :=\n  {proof}"


def _at_head(plan):
    """Control register obligations in addition to the element cursor."""
    sk, a = plan.program.skeleton, plan.interface
    if sk.kind == "pointer-end":
        return f"g[{sk.bound}] = addr s.regs.gpr[{a.input}] n"
    if sk.kind == "count-up":
        index = "(i+1)" if plan.view.index_origin else "i"
        return f"(g[{sk.counter}] = BitVec.ofNat 64 {index} ∧ g[{sk.bound}] = s.regs.gpr[{a.length}])"
    return f"g[{sk.counter}].toNat = n - i"


def _control(plan, body, simp):
    sk = plan.program.skeleton
    if sk.kind == "pointer-end":
        if not body:
            if plan.interface.end:
                return [f"· simpa [{simp}] using inp.endEq"]
            return [f"· simp [{simp}, scaled, addr]"]
        return [f"· simpa [{simp}] using hcount"]
    if sk.kind == "count-up":
        if not body:
            return [f"· simp [{simp}]"]
        return [f"· simp [{simp}, hindex, hcount, BitVec.ofNat_add]"]
    if not body:
        return [f"· simpa [{simp}] using inp.len"]
    return [f"· simp [{simp}, BitVec.toNat_ofNat]",
            f"  have := s.regs.gpr[{plan.interface.length}].isLt", "  have := inp.len", "  omega"]


def _flag_test(tag, rule):
    """Test the decoded condition using the original CMP operand order."""
    if tag == 8:
        return rule
    if tag == 9:
        return f"Loop.lsOfHigher ({rule})"
    flag = ("eqFlag", "neFlag", "hsFlag", "loFlag")[tag]
    return f"Loop.{flag} ({rule})"


def _compare(plan, cmp, kind, prev, j, tag, taken, registers=None):
    """Resolve the actual flag producer, even across intervening writes."""
    src, f, simp = cmp
    a = plan.interface
    # Indexed write folds already fix the induction registers in the skeleton.
    sk = plan.program.skeleton
    counter, limit = registers or (sk.counter, sk.bound)
    rm, rn = f[2], f[4]
    canonical = REVERSED_ORDER.get(tag, tag)
    guard = f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds {tag}#4 fl = {taken} := by"
    proof = [guard,
             f"  refine ⟨(AddSubShift.result true true ⟨1,0,{rm},0,{rn},31⟩ (IsaWitness.Release.Export.KitL1.onGpr {src}.g)).2, rfl, ?_⟩"]
    advancing = kind in ("back", "exit")
    index = "(i+1)" if advancing else "0"
    if sk.kind == "pointer-end":
        root = f"s.regs.gpr[{a.input}]"
        cursor, bound = f"addr {root} {index}", f"addr {root} xs.length"
        if advancing:
            first = f"simp [{simp}, hptr, addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]"
            last = f"simpa [{simp}] using hcount"
        else:
            first = f"simp [{simp}, addr]"
            last = (f"simpa [{simp}] using inp.endEq" if a.end else
                    f"simp [{simp}, scaled, addr]")
        rule = (f"Loop.cursorEq {root}" if a.width == 8 else
                f"Loop.cursorEqSized {root} {a.width} (by decide)")
        reach = f"{rule} (i := {index}) (by omega) inp.low"
    else:
        cursor, bound = "BitVec.ofNat 64 (i+1)", f"s.regs.gpr[{a.length}]"
        first = f"simp [{simp}, hindex, BitVec.ofNat_add]"
        last = f"simpa [{simp}] using hcount"
        reach = None
    proof += [f"  have now : {src}.g[{counter}] = {cursor} := by",
              f"    {first}",
              f"  have limit : {src}.g[{limit}] = {bound} := by",
              f"    {last}"]
    cmp_rule = "cmpZero"
    extra = ""
    if canonical in (2, 3):
        cmp_rule = "cmpHigher" if tag in REVERSED_ORDER else "cmpOrdered"
        extra = " ordered"
        proof += [f"  have ordered : {src}.g[{counter}].toNat ≤ {src}.g[{limit}].toNat := by",
                  "    rw [now, limit]"]
        if sk.kind == "pointer-end":
            proof.append(f"    exact Loop.cursorLe {root} {a.width} (i := {index}) (by omega) inp.low")
        else:
            proof += ["    rw [BitVec.toNat_ofNat, inp.len]", "    exact Nat.le_trans (Nat.mod_le _ _) (by omega)"]
    eq = f"({src}.g[{rn}] == {src}.g[{rm}])"
    rule = f"Loop.{cmp_rule} {src}.g {rm} {rn} (by decide) (by decide){extra}"
    proof += [f"  have test := {_flag_test(tag, rule)}",
              f"  change _ = {'!' if canonical & 1 else ''}{eq} at test",
              "  rw [test, now, limit]",
              f"  have comparison : ({cursor} == {bound}) = ({index} == xs.length) := by"]
    if reach:
        proof.append(f"    exact {reach}")
    else:
        proof += ["    apply Bool.eq_iff_iff.mpr",
                  "    rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]",
                  f"    have := s.regs.gpr[{a.length}].isLt", "    have := inp.len", "    omega"]
    if rn != counter:
        proof += [f"  have swap : ({bound} == {cursor}) = ({cursor} == {bound}) := by",
                  "    apply Bool.eq_iff_iff.mpr", "    rw [beq_iff_eq, beq_iff_eq, eq_comm]",
                  "  rw [swap]"]
    truth = "true" if kind in ("skip", "exit") else "false"
    equality = "beq_iff_eq.mpr" if truth == "true" else "beq_false_of_ne"
    proof += [f"  have answer : ({index} == xs.length) = {truth} := {equality} (by omega)",
              "  rw [comparison, answer] <;> rfl"]
    return proof


def _field_read(plan, j, prev, simp, base):
    row = plan.program.rows[j]
    w = plan.program.windows[j]
    address = effective(row, prev)
    off = w.offset
    at = f"addr {base} i" + (f" + {off}#64" if off else "")
    delta = access(row)[3]
    return [f"let d{j} := d.f{off}",
            f"have loc{j} : {address} = {at} := by",
            f"  change {prev}.g[{w.base}] + BitVec.ofInt 64 ({delta}) = _",
            f"  have biasEq : {plan.view.bias}#64 + BitVec.ofInt 64 ({delta}) = {off}#64 := by decide",
            f"  have cursor : {prev}.g[{w.base}] = addr {base} i + {plan.view.bias}#64 := by",
            f"    simpa [{simp}] using hptr",
            "  rw [cursor, BitVec.add_assoc, biasEq]" + ("" if off else " <;> simp"),
            f"have span{j} : SpanAt (dataScope s xs) {address} {w.size} {w.size} := by",
            f"  rw [loc{j}]; exact inp.span{off} i hi",
            f"have perm{j} : ReadOK s {prev}.V {address} {w.size} d{j} := by",
            f"  rw [loc{j}]; exact inp.read{off} i hi"]


def _field_test(plan, cmp, prev, j, tag, taken):
    src, f, simp = cmp
    rm, rn = f[2], f[4]
    field = plan.view.tag
    selector = plan.view.selector
    data = rn if rm == selector else rm
    swap = [] if rm == selector else [
        f"  have swapped : (key == d.f{field}) = (d.f{field} == key) := by",
        "    apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, beq_iff_eq, eq_comm]",
        "  rw [← swapped] at selected"]
    rule = "neFlag" if tag else "eqFlag"
    return [f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds {tag}#4 fl = {taken} := by",
            f"  refine ⟨(AddSubShift.result true true ⟨0,0,{rm},0,{rn},31⟩ (IsaWitness.Release.Export.KitL1.onGpr {src}.g)).2, rfl, ?_⟩",
            f"  have loaded : WordResult.low {src}.g[{data}] = d.f{field} := by",
            f"    simp [{simp}, WordResult.low_widen]",
            f"  have passed : WordResult.low {src}.g[{selector}] = key := by",
            f"    simpa [{simp}, hkey, WordResult.low] using inp.key",
            f"  have check := Loop.{rule} (Loop.cmpZeroW {src}.g {rm} {rn} (by decide) (by decide))",
            f"  change _ = {'!' if tag else ''}(WordResult.low {src}.g[{rn}] == WordResult.low {src}.g[{rm}]) at check",
            f"  have selected : (d.f{field} == key) = {str((taken == 'true') != bool(tag)).lower()} := datum",
            *swap, "  rw [check, loaded, passed, selected] <;> rfl"]


def _indexed_address(plan, j, prev, simp):
    """Project a fixed base and a scaled, pre-increment counter."""
    w = plan.program.windows[j]
    g, ix = f"{prev}.g", w.index
    shift = w.size.bit_length() - 1
    return [
        f"  have offset : regOffsetG {ix} 3 {shift} {g} = {g}[{ix}] <<< ({shift} : Nat) :=",
        f"    CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx",
        f"      {ix} {shift} (by decide) (IsaWitness.Release.Export.KitL1.onGpr {g})",
        f"  have idx : {g}[{ix}] = BitVec.ofNat 64 i := by simpa [{simp}] using hindex",
        f"  have ptr : {g}[{w.base}] = s.regs.gpr[{plan.interface.input}] := by",
        f"    simpa [{simp}] using hptr",
        "  rw [offset, idx]",
        f"  change {g}[{w.base}] + _ = _",
        "  rw [ptr, addr]",
        f"  apply congrArg (fun v : BitVec 64 => s.regs.gpr[{plan.interface.input}] + v)",
        "  have lim := inp.low",
        "  have fits : i < 2^64 := by omega",
        "  apply BitVec.eq_of_toNat_eq",
        "  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,",
        "    Nat.mod_eq_of_lt fits, BitVec.toNat_ofNat, Nat.mul_comm i] <;> rfl"]


def _edge(plan, path, guard):
    """Apply the shared body in binder order and project its boundary."""
    p, a, kind = plan.program, plan.interface, path.kind
    ns = f"path{p.paths.index(path)}"
    body = kind in ("back", "exit")
    base = f"s.regs.gpr[{a.input}]"
    acc = plan.accumulator
    sk = p.skeleton
    cmp = None
    if body:
        counter = "⟨hindex,hcount⟩" if sk.kind == "count-up" else "hcount"
        key = "hkey," * plan.view.record + "".join(f"harg{r}," for r, _ in plan.view.kept)
        lines = [f"rintro u start ⟨g,snap,kept,hacc,{key}{counter},hptr⟩",
                 "have hi : i < xs.length := by omega",
                 "let d := xs[i]",
                 "let t : StateSnap := { initial s with g := g }",
                 "have origin : t.g = g := rfl"]
    else:
        lines = ["intro u start snap", "let t := initial s",
                 "have origin : t.g = s.regs.gpr := rfl"]
        if sk.kind == "pointer-end" and not a.end and a.width == 1:
            # A zero shift disappears during simplification. Bind the original
            # count itself, before a byte load can reuse that register.
            lines += [f"have scaled : s.regs.gpr[{a.length}] = BitVec.ofNat 64 xs.length := by",
                      "  rw [← inp.len, BitVec.ofNat_toNat, BitVec.setWidth_eq]"]
        elif sk.kind == "pointer-end" and not a.end:
            lines += [f"have scaled : (s.regs.gpr[{a.length}] <<< ({a.width.bit_length()-1} : Nat)) = BitVec.ofNat 64 ({a.width} * xs.length) := by",
                      "  apply BitVec.eq_of_toNat_eq",
                      "  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, inp.len, BitVec.toNat_ofNat, Nat.mul_comm] <;> rfl"]
    args, names = "", ["origin"]
    edges = dict(path.edges)
    written = set()
    effects = {step.word: step for b in p.blocks for step in b.steps}
    prev = "t"
    for j in path.words[:path.before_ret]:
        r = p.rows[j]
        f, tag = r.fields, r.tag
        simp = ", ".join(names)
        data = "d"
        if j in p.windows and plan.view.record:
            data = f"d.f{p.windows[j].offset}"
            lines += _field_read(plan, j, prev, simp, base)
            args += f" d{j}"
        elif j in p.windows:
            address = effective(r, prev)
            ptr = p.windows[j].base
            lines.append(f"have loc : {address} = addr {base} i := by")
            if plan.indexed:
                lines += _indexed_address(plan, j, prev, simp)
            else:
                offset = " + 0#64" if not tag.endswith("Post") else ""
                lines += [f"  change {prev}.g[{ptr}]{offset} = _",
                          f"  simpa [{simp}] using hptr"]
            lines += [
                f"have span{j} : SpanAt (dataScope s xs) {address} {a.width} {a.width} := by",
                "  rw [loc]; exact inp.span hi",
                f"have perm{j} : ReadOK s {prev}.V {address} {a.width} d := by",
                "  rw [loc]; exact inp.read i hi",
                f"let d{j} := d"]
            args = " d"
        elif tag == "cbz":
            test = str(edges[j] == r.targets[0]).lower()
            if j == sk.guard:
                branch = ("beq_iff_eq.mpr edge" if kind == "skip" else
                          "beq_false_of_ne (Nat.ne_of_gt edge)")
                target, origin = "xs.length", f"simpa [{simp}] using inp.len"
            else:
                branch = "datum"
                target, origin = "d.toNat", f"simp [{simp}]"
                if a.width < 8:
                    origin = f"have := d.isLt; simp [{simp}, BitVec.toNat_setWidth] <;> omega"
            lines += [f"have guard{j} : cbzIsZero 1#1 {f[-1]} {prev}.g = {test} := by",
                      f"  have n : {prev}.g[{f[-1]}].toNat = {target} := by",
                      f"    {origin}",
                      f"  exact (Loop.zero64 _ {f[-1]} (by decide) n).trans ({branch})"]
        elif tag == "cbnz":
            test = str(edges[j] == r.targets[0]).lower()
            branch = ("beq_false_of_ne (by omega)" if kind == "back"
                      else "beq_iff_eq.mpr (by omega)")
            lines += [f"have guard{j} : (!cbzIsZero 1#1 {f[-1]} {prev}.g) = {test} := by",
                      f"  have n : {prev}.g[{f[-1]}].toNat = xs.length - (i+1) := by",
                      f"    simp [{simp}, BitVec.toNat_ofNat]",
                      f"    have := s.regs.gpr[{a.length}].isLt", "    have := inp.len", "    omega",
                      f"  rw [Loop.zero64 _ {f[-1]} (by decide) n,",
                      f"      show (xs.length - (i+1) == 0) = {str(kind != 'back').lower()} from {branch}]",
                      "  rfl"]
        elif (tag == "subsImm" and j == sk.comparison) or _decrements(p, r):
            cmp = None
            fields = "⟨" + ",".join(map(str, f)) + "⟩"
            lines += [f"let x : AddSubImm.Fields := {fields}",
                      f"let regs := snapRegs (site img {j}) {prev}.g {prev}.sp 0#4",
                      "have cnt : (IsaWitness.Release.Export.KitL1.op64U x.Rn regs).toNat = xs.length - i := by",
                      f"  change {prev}.g[{f[2]}].toNat = _",
                      f"  simpa [{simp}] using hcount",
                      f"obtain ⟨dec,{'_' if tag == 'subImm' else 'test'}⟩ := Loop.countdown64 x regs hi rfl rfl cnt"]
        elif tag == "subsShift":
            cmp = (prev, f, simp)
        elif tag == "condBranch" and cmp is not None:
            test = str(edges[j] == r.targets[0]).lower()
            if plan.view.record and cmp[1][0] == 0:
                lines += _field_test(plan, cmp, prev, j, f[-1], test)
            else:
                producer = loop_condition.producer(p.rows, path, j)
                registers = plan.comparisons[path.words, producer]
                lines += _compare(plan, cmp, kind, prev, j, f[-1], test, registers)
        elif tag == "condBranch":
            test = str(edges[j] == r.targets[0]).lower()
            lines += [f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds {f[-1]}#4 fl = {test} := by",
                      "  refine ⟨(IsaWitness.Release.Export.KitL1.addSubImmU true x regs).2, rfl, ?_⟩"]
            if f[-1] == 0:
                lines += ["  have invert (fl : BitVec 4) : condHolds 0#4 fl = !condHolds 1#4 fl := by",
                          "    change (Sail.BitVec.extractLsb fl 2 2 == 1#1) = !(!(Sail.BitVec.extractLsb fl 2 2 == 1#1))",
                          "    simp", "  rw [invert]"]
            lines.append("  rw [test]; simp [edge]")
        nxt = f"v{j}"
        lines.append(f"let {nxt} := {ns}.after{j} img t{args}")
        if tag in compare_value.SELECTS:
            k = loop_condition.producer(p.rows, path, j)
            pos = path.words.index(k)
            source = f"v{path.words[pos-1]}" if pos else "t"
            lines.append(loop_condition.select_step(r, j, prev, nxt, k, p.rows[k], source))
        else:
            lines.append(_update(r, j, prev, nxt, data, decrement=_decrements(p, r),
                                 signed=not plan.view.record))
        names.append(f"eq{j}")
        written.update(effects[j].writes)
        prev = nxt
    actual = " ".join(p.arguments(path))
    terminal = plan.view.record and path.returns
    if not terminal:
        lines += [f"obtain ⟨v,pathRun,stop,result,log⟩ := {ns}.body l good det s (dataScope s xs)",
                  f"  t {actual} u start snap"]
    lines += [f"have saved : Same s {prev}.g := by", "  intro j hj high"]
    different = [f"show {r} ≠ j by omega" for r in sorted(written)]
    keep = ", ".join(names + different)
    lines.append(f"  simpa [{keep}] using kept j hj high" if body else f"  simp [{keep}]")
    reg = a.result if path.returns else acc
    value = plan.values[kind, guard].apply("acc", "d") if body else f"{plan.seed}#64"
    lines.append(f"have value : {prev}.g[{reg}] = {value} := by")
    facts = ["hacc", *(f"harg{r}" for r, _ in plan.view.kept)] if body else []
    if kind == "skip" and plan.empty_count:
        lines += [f"  have emptyCount : s.regs.gpr[{a.length}] = 0#64 := by",
                  "    apply BitVec.eq_of_toNat_eq", "    rw [inp.len, edge]", "    rfl"]
        facts.append("emptyCount")
    normal = ", ".join(names + facts)
    commute = plan.values[kind, guard].commute if body else None
    close = f" <;> exact {commute} _ _" if commute else ""
    lines.append(f"  simp [{normal}]{close}")
    weak = "⟨result.1,result.2.1,result.2.2.1,trivial,result.2.2.2.2⟩"
    if path.returns:
        post = f"fun _ h => ⟨{prev}.g,⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩,saved,value⟩"
        if terminal:
            lines += ["have emptyLog : Recorded plan E (dataScope s xs) 0 u u :=",
                      "  ⟨SysRun.refl E u,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩",
                      f"exact {ns}.finish l good det s (dataScope s xs) t {actual}",
                      "  (Run.refl E u) emptyLog start snap low lr (saved 30 (by decide) (by decide))",
                      f"  ({post})"]
        else:
            lines.append(emit_exit(p.rows, path.words[-1], out=prev, run="pathRun", cursor="stop",
                                   snap="result", log="log", saved="saved 30 (by decide) (by decide)",
                                   post=post, cost="rfl"))
    else:
        more = "?_," * (plan.view.record + len(plan.view.kept))
        lines += [f"refine ⟨v,pathRun,stop,⟨{prev}.g,{weak},saved,value,{more}?_,?_⟩,log⟩"]
        simp = ", ".join(names)
        if plan.view.record:
            lines.append(f"· simpa [{simp}] using hkey" if body else f"· simp [{simp}]")
        for r, _ in plan.view.kept:
            lines.append(f"· simpa [{simp}] using harg{r}" if body else
                         f"· simp [{simp}]" if r in plan.view.parameters else
                         f"· first | (simp [{simp}]; done) | (simp [{simp}]; decide +kernel)")
        lines += _control(plan, body, simp)
        if plan.indexed:
            lines.append(f"· simpa [{simp}] using hptr" if body else f"· simp [{simp}]")
        elif body:
            lines.append(f"· simp [{simp}, hptr, addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]")
        else:
            lines.append(f"· simp [{simp}, addr]")
    return indent("\n".join(lines), "  ")


def _contract(plan, key, path):
    p = plan.program
    selector = " key" if plan.view.record else ""
    kind, guard = key
    args = " (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)" if path.returns else ""
    body = kind in ("back", "exit")
    if body:
        bounds = "i+1 <" if kind == "back" else "i+1 ="
        if plan.early and guard:
            bounds = "i <"
        args += f"\n    (i : Nat) (edge : {bounds} xs.length) (acc : BitVec 64)"
        element = "(xs[i]'(by omega))"
        if guard is not None:
            args += f"\n    (datum : ({plan.view.test(element)}) = {str(guard).lower()})"
        left = "(Head s xs.length i acc)"
        value = f"({plan.values[key].apply('acc', element)})"
    else:
        rel = "xs.length = 0" if kind == "skip" else "0 < xs.length"
        args += f" (edge : {rel})"
        left, value = "(atSnap s (initial s))", str(plan.seed)
    pc = f"(site img {path.words[0]})"
    if path.returns:
        contract, post = "Loop.ReturnedN", f"(Done s {value})"
    else:
        contract = "RecordedContractN"
        pc += f" (site img {p.skeleton.head})"
        post = f"(Head s xs.length {'(i+1)' if body else '0'} {value})"
    return f"""theorem foldPath{p.paths.index(path)} (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs{selector}){args} :
    {contract} plan E (dataScope s xs) {path.cost}
      {pc} {left} {post} := by
{_edge(plan, path, guard)}
"""


def _arm(plan, kind, stop=False):
    proof = plan.joins[kind].proof
    if kind in ("skip", "enter"):
        return "intro edge\n" + proof
    intro = "intro i edge datum acc" if plan.early else "intro i edge _ acc"
    if plan.early and kind == "exit":
        proof = _select(plan.program, plan.paths, kind, plan.view, reached=stop).proof
    if (kind, True) in plan.paths:
        intro += "\nhave hi : i < xs.length := by omega"
    return intro + "\n" + proof


def emit(plan):
    """The author supplies only initialization, step and exit equations."""
    a, p = plan.interface, plan.program
    proof = "\n".join(_contract(plan, key, path) for key, path in plan.paths.items())
    length = "_n" if p.skeleton.kind == "count-up" else "n"
    domain, ty = plan.view.domain, plan.view.element_type
    hit = plan.view.predicate() if plan.early else f"(fun _ : {ty} => false)"
    kept = "".join(f"g[{r}] = {value} ∧ " for r, value in plan.view.kept)
    selector = kept
    extra = bias = ""
    image = "Image"
    if plan.view.record:
        selector = f"g[{a.selector}] = s.regs.gpr[{a.selector}] ∧ {kept}"
        extra = " {key : BitVec 32}"
        bias = f" + {plan.view.bias}#64"
        if not a.labels:
            image = "BitVec 64"
    base = f"s.regs.gpr[{a.input}]"
    cursor = base if plan.indexed else f"addr {base} i{bias}"
    next_op = plan.update("acc", "d")
    step_op = plan.update("(inv p)", "a")
    k, e, b, z = (j.cost for j in plan.joins.values())
    if plan.early:
        stopped = plan.values["exit", True]
        stop_op = stopped.apply("acc", "d")
        end = stopped.apply("(inv p)", "a")
        clean = "(∀ b ∈ p, (b.toNat == 0) = false) →"
        premise = f"""(step : ∀ (p : {domain}) (a : {ty}), {clean}
      if a.toNat == 0 then ∀ tail, {end} = f ((p ++ [a]) ++ tail)
      else {step_op} = inv (p ++ [a]))
    (exitEq : ∀ p : {domain}, {clean} inv p = f p)"""
        equations = "step exitEq"
        stop = _arm(plan, "exit", stop=True)
        apply = "exact joined s start (startSnap s)"
    else:
        stop_op = "acc"
        premise = f"""(step : ∀ p (a : {ty}), ({step_op}) = inv (p ++ [a]))
    (exitEq : ∀ p, inv p = f p)"""
        equations = "(fun p a _ => step p a) (fun p _ => exitEq p)"
        stop = "intro _ _ h; contradiction"
        apply = "rw [Loop.visits_full] at joined\n    exact joined s start (startSnap s)"
    arms = [_arm(plan, key) for key in plan.joins] + [stop]
    cases = "\n".join("  · " + indent(arm, "    ")[4:] for arm in arms)
    if plan.view.record:
        claim = "theorem prove (img : BitVec 64) : Spec img model := by"
        if a.labels:
            claim = """theorem prove (img : Image) (shape : Certify.RecordShape)
    (f : List Record → BitVec 32 → BitVec 64) (fit : shape = abi)
    (value : ∀ xs key, model xs key = f xs key) : Spec img shape f := by
  have eq : model = f := funext fun xs => funext (value xs)
  subst f
  refine ⟨fit, ?_⟩"""
        title = f"""def update (key : BitVec 32) (acc : BitVec 64) (d : Record) : BitVec 64 :=
  {next_op}

def model (xs : List Record) (key : BitVec 32) := xs.foldl (update key) {plan.seed}

{claim}
  intro plan E s xs key l good det start inp low lr
  let inv := fun ys => model ys key
  have init : {plan.seed} = inv [] := rfl
  have step : ∀ p (a : Record), ({step_op}) = inv (p ++ [a]) := by
    intro p a
    simp only [inv, model, List.foldl_append, List.foldl_cons, List.foldl_nil, update]"""
        model = "inv"
        equations = "(fun p a _ => step p a) (fun _ _ => rfl)"
    elif plan.view.parameters:
        regs = plan.view.parameters
        names = " ".join(f"v{r}" for r in regs)
        values = " ".join(f"s.regs.gpr[{r}]" for r in regs)
        binders = f"({names} : BitVec 64)"
        inv_type = "BitVec 64 → " * len(regs) + f"{domain} → BitVec 64"
        rhs = plan.update(f"(prefixInv {names} p)", "a")
        for r in regs:
            rhs = rhs.replace(f"s.regs.gpr[{r}]", f"v{r}")
        title = f"""theorem prove (img : Image) (shape : {a.shape}) (f : {a.array_type})
    (fit : shape = abi) (prefixInv : {inv_type})
    (initialEq : ∀ {binders}, {plan.seed} = prefixInv {names} [])
    (advance : ∀ {binders} p (a : {ty}), ({rhs}) = prefixInv {names} (p ++ [a]))
    (finish : ∀ {binders} p, prefixInv {names} p = f p {names}) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s xs l good det start inp low lr
  let inv := prefixInv {values}
  let result := fun ys => f ys {values}
  have init := initialEq {values}
  have step := advance {values}
  have exitEq := finish {values}"""
        model = "result"
    else:
        title = f"""theorem prove (img : Image) (shape : {a.shape}) (f : {domain} → BitVec 64)
    (fit : shape = abi) (inv : {domain} → BitVec 64) (init : {plan.seed} = inv [])
    {premise} :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s xs l good det start inp low lr"""
        model = "f"
    return f"""def Head (s : State) ({length} i : Nat) (acc : BitVec 64) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[{plan.accumulator}] = acc ∧ {selector}{_at_head(plan)} ∧
    g[{plan.cursor}] = {cursor}

section
variable {{img : {image}}} {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{xs : {domain}}}{extra}

{proof}
end

{title}
  suffices joined : Loop.ReturnedN plan E (dataScope s xs)
      (Loop.returnCost {k} {e} {_cost(b)} {_cost(z)} (Loop.visits {hit} xs))
      (site img 0) (atSnap s (initial s)) (Done s ({model} xs)) by
    {apply}
  refine Loop.foldReturn (plan := plan) (E := E) (scope := dataScope s xs)
    (pc := site img 0) (head := site img {p.skeleton.head}) (pre := atSnap s (initial s))
    (skipCost := {k}) (enterCost := {e}) xs inv {model} {plan.seed} {hit}
    (fun acc d => {next_op}) (fun acc {'d' if 'd' in stop_op else '_'} => {stop_op}) (Head s xs.length) (Done s)
    {_cost(b)} {_cost(z)} init {equations} ?_ ?_ ?_ ?_ ?_
{cases}
"""


def emit_listing(plan, namespace):
    """Assemble the placed record-view theorem from the same path renderer."""
    from . import compose_listing, record_spec, typed_spec

    if not plan.view.record:
        raise ValueError("expected a record view for a standalone selector fold")
    source = compose_listing.emit(plan.program, namespace, finish=True)
    imports = "".join(f"import CertiFFI.Card.Entry.CallSafety.{name}\n"
                      for name in ("LoopCompare", "LoopFold"))
    close = f"end {namespace}\nend\n"
    spec = record_spec.emit(plan.program.rows, plan.interface, steps=plan.steps)
    return (imports + source.removesuffix(close) + typed_spec.emit_common()
            + spec + "\n" + emit(plan) + "\n" + close)
