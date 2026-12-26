# SPDX-License-Identifier: Apache-2.0
"""Recognize dst[i] := f(dst[i], a[i], b[i], scalars) in the composed paths of a loop.

At the loop head every live register is a setup value plus stride * i. The
stored value is followed as an expression, and its low bits become a term over
the declared elements. This module only selects the statement and the
refusals. map_fold emits the equations and Lean checks them.
"""
from dataclasses import dataclass

from .compose import Gap, compose
from .exit_value import LIMIT
from .loop_condition import producer
from .loop_memory import access
from .loop_stop import REVERSED_ORDER, cursor_order
from .loop_skeleton import _add, _reg, _walk
from .map_value import Node, constant, element, follow
from .scalar import operation
from .transfer import writes_flags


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


def _visiting(heads):
    """Registers at the start of visit i. A moving register is an address or a counter."""
    return {h.reg: Value(_atom(h.raw("i")), None if h.stride else h.setup.node) for h in heads}


def _loaded(a, array):
    name = f"e{array.index}"
    return Value(name if array.bits == 64 else f"({name}.setWidth 64)", Node("load", 64, array))


def _advanced(value, delta):
    return Value(f"{_atom(value.raw)} + {delta}#64")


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
    if t == "rev16":
        raise Gap(i, t, "array map", "REV16 is not supported in a loop over an array")
    if t in ("udiv", "sdiv", "smulh", "eonShift"):
        raise Gap(i, t, "array map", f"{t.removesuffix('Shift').upper()} is not supported in a loop over an array")
    if t == "csinc":
        # _visit checks the reaching compare. Only the counter may use this unit.
        return rd, Value("1#64")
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
    wanted = {x.reg: x for x in (a.dst, *a.sources)}
    if len(window.terms) != 1 or window.terms[0][1] != 1 or window.terms[0][0] not in wanted:
        return None
    size = wanted[window.terms[0][0]].size
    view = window.offset, window.count_scale, window.stride
    if view == (0, 0, size):
        return wanted[window.terms[0][0]], False
    if view == (-size, size, -size):
        return wanted[window.terms[0][0]], True
    return None


def _visit(p, a, path, heads):
    """Follow one visit. Return the stored element and the arrays it depends on."""
    state = _visiting(heads)
    stored = None
    down = set()
    for i in path.words[:path.before_ret]:
        row = p.rows[i]

        def need(ok, why):
            if not ok:
                raise Gap(i, row.tag, "array map", why, paths=(path,))
        w = p.windows.get(i)
        if w is None:
            if row.tag == "csinc":
                k = producer(p.rows, path, i)
                test = p.rows[k]
                need(p.skeleton.kind == "countdown" and p.skeleton.counter == a.bound
                     and not a.end and row.fields[1:4] == (31, 0, 31) and row.fields[-1] < 31
                     and test.tag == "subsImm" and test.fields == (1, 31, a.bound, 0, 0),
                     "in a loop that writes an array, the tool can read CSINC (also shown as CSET or CINC) only in one "
                     f"form, as a part of counting the remaining elements down. It cannot read it here: {LIMIT}")
            need(not any(s.access for b in p.blocks for s in b.steps if s.word == i),
                 "memory access outside the declared arrays")
            if (out := _transfer(i, row, state)):
                state[out[0]] = out[1]
            continue
        need(not row.tag.endswith("Pre"), "an access that moves the pointer first (pre-index) is not supported in a "
                                          "loop that writes an array")
        owner = next((x for x in (a.dst, *a.sources) if w.terms == ((x.reg, 1),)), None)
        if owner:
            need(w.size == owner.size,
                 f"{8 * w.size}-bit access, but the header declares {owner.bits}-bit elements at X{owner.reg}")
        found = _array(a, w)
        need(found, "the address is not element i of an array in the header, counted up from the start "
                    "or down from the end")
        array, falling = found
        down.add(falling)
        _, _, rt, _, wb = access(row)
        if w.write:
            need(array is a.dst, f"store into the source array at X{array.reg}")
            need(stored is None, "second store in one visit")
            value = constant(0) if rt == 31 else state[rt].node if rt in state else None
            need(value, "the tool cannot show that the stored value is computed only from the elements of this visit, "
                        f"the number arguments and fixed numbers. If it is, {LIMIT}")
            stored = element(value, a.dst.bits, i, row)
        else:
            need(array is not a.dst or a.dst.view == "rw",
                 "the loop reads the destination, so declare it rwArray")
            need(stored is None or (array is not a.dst and not array.same),
                 "load after the store of this visit")
            need(rt != w.base, "load into its own base register")
            state[rt] = _loaded(a, array)
        if wb is not None:
            state[w.base] = _advanced(state[w.base], wb)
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
    for i, row in enumerate(p.rows):
        need(row.tag not in ("ldrbReg", "strbReg") or row.fields[1:3] == (3, 0), "this form of the byte access (SXTX, or LSL #0 written out) is not "
             "supported in a loop that writes an array", i)
    need(sk.kind in ("countdown", "count-up", "pointer-end") and
         abs(sk.step) in ((a.size,) if sk.kind == "pointer-end" else (1, a.size)),
         "expected a count that moves by one, or a pointer or byte offset that moves by one element", sk.head)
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
             f"the tool cannot follow X{r} from one visit to the next. It can follow only a 64-bit register that stays "
             "the same or moves by the same fixed step in each visit. A value that depends on earlier elements is not "
             f"supported. If X{r} holds no such value, {LIMIT}",
             sk.head, paths["back"])
        need(r in states["enter"], f"X{r} is read before it is set", sk.head)
        heads.append(Head(r, states["enter"][r], change[0]))
    if a.returns:
        need(next(h for h in heads if h.reg == a.dst.reg) == Head(a.dst.reg, _entry(a)[a.dst.reg], 0)
             and states["skip"][a.dst.reg] == _entry(a)[a.dst.reg],
             f"the tool cannot show that the function returns the original pointer to the array in X{a.dst.reg}. If the "
             f"function does not return it, declare returns void. If it does, {LIMIT}", sk.head)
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
            if tag == 8 and src and src.tag == "subsImm":
                need(path.kind in ("back", "exit") and sk.kind == "countdown" and not a.end
                     and sk.counter == a.bound
                     and src.fields == (1, 31, sk.counter, 1, 0) and producer == sk.comparison,
                     "expected B.HI after comparing the old count to one", i, path)
                continue
            full = src and (src.tag == "subsImm" and src.fields[0] or
                            src.tag == "subsShift" and src.fields[:2] == (1, 0) and src.fields[3] == 0
                            and src.fields[-1] == 31)
            ordered = tag in (2, 3) or tag in REVERSED_ORDER and sk.kind == "pointer-end"
            need(full and (tag in (0, 1) or ordered and src.tag == "subsShift"),
                 "expected a 64-bit equality or unsigned bound test of the loop", i, path)
            if ordered and path.kind in ("back", "exit"):
                _, current, limit = cursor_order(tag, src.fields[4], src.fields[2])
                cursor = next((h for h in heads if h.reg == sk.counter), None)
                need(current == sk.counter and limit == sk.bound and cursor and
                     (sk.kind == "count-up" or p.inputs and _array(a, next(
                         w for w in p.windows.values() if w.base == sk.counter))[0] is a.dst),
                     "an ordered end test needs the advancing counter or destination cursor and the stable bound", i, path)
    # Compare the induction distance in entry registers, allowing a copied
    # count or a byte cursor. The end pointer already counts bytes.
    if a.end:
        expected = _add(_reg(a.bound), _reg(a.dst.reg), -1)
        need(abs(sk.step) == a.size, "endAt requires a byte step equal to the element size", sk.comparison)
        clause = "endAt"
    else:
        expected = _add((0, ()), _reg(a.bound), abs(sk.step))
        clause = "length"
    need(sk.distance == expected, f"loop bound disagrees with {clause} x{a.bound}", sk.guard)
    return Plan(p, a, down, tuple(heads), text, used)
