# SPDX-License-Identifier: Apache-2.0
"""Recognize guarded scalar reductions from decoded listing and transfer rows.

Indices refer to the original listing. A candidate still needs the listing
binding, placement and entry/iteration contracts for the actual machine.
"""
from dataclasses import dataclass

from ..emit_walk import detect_back_edges
from ..encodings import decode
from ..kernel_encodings import ALL_ENCODINGS
from .loop import LoopGap, infer_loops
from .transfer import Expr, memory, trace, writes


@dataclass(frozen=True)
class Gap:
    word: int
    reason: str
    kind: str = "unsupported form"
    # Local observations only. No recurrence or reachability is assumed.
    head: int | None = None
    latch: int | None = None
    # (word, base register, memory width in bytes, signed writeback, write)
    accesses: tuple[tuple[int, int, int, int | None, bool], ...] = ()


@dataclass(frozen=True)
class LoopShape:
    guard: int
    head: int
    latch: int
    exit: int
    counter: int
    width: int
    cursor: int
    base: int
    stride: int
    load: int
    element: int
    accumulator: int
    init: int
    zero: int
    update: int
    op: str
    decrement: int
    enter_cost: int
    body_cost: int
    zero_target: int
    element_size: int
    guard_source: int
    cursor_init: int | None
    body: tuple[int, ...]
    counter_step: int
    bound: int
    kind: str = "countdown"


def _check(ok, i, reason):
    if not ok:
        raise LoopGap(i, reason)


def _last(rows, end, r):
    return next((i for i in range(end-1, -1, -1) if r in writes(rows[i])), None)


def _reduction(rows, head, latch):
    # The zero-trip and nonempty paths must enter their respective destinations
    # at equal cost, so no setup may be skipped between CBZ and the head.
    for i, row in enumerate(rows):
        if row.tag in ("movz", "movn"):
            _check(row.fields[1] < (2 << row.fields[0]), i, "reserved move-wide shift")
        if row.flow == "call":
            raise LoopGap(i, "child effects needed inside array path")
        if row.flow in ("branch", "jump") and i not in (head-1, latch):
            if head <= i < latch:
                raise LoopGap(i, "conditional body needs an early-exit or split-path invariant")
            if i < head and row.tag == "cbz" and row.targets[0] == latch+1:
                raise LoopGap(i, "zero-trip path skips setup and has a different entry cost")
            raise LoopGap(i, "additional entry, exit or conditional path")
    _check(head > 0 and rows[head-1].tag == "cbz", head,
           "missing immediate zero-trip guard or unequal entry costs")
    guard = head-1
    _check(rows[guard].targets == (latch+1, head), guard, "guard bypass misses loop exit")
    _check(latch+2 == len(rows) and rows[-1].tag == "ret" and rows[-1].fields == (30,),
           latch+1, "need a single direct return at the common exit")
    body = tuple(range(head, latch+1))
    for i in body[:-1]:
        mem = memory(rows[i])
        if mem and rows[i].tag.startswith("st"):
            raise LoopGap(i, "store requires a writable prefix and alias invariant")
    loop, = infer_loops(rows, preserves={})
    c = loop.counter
    _check(loop.guard == guard and c.step == -1 and c.limit == 0 and loop.count is None,
           latch, "expected a guarded unit countdown to zero")
    dec, = (u.word for u in loop.updates if u.reg == c.reg)
    _check(rows[dec].tag in ("subsImm", "subImm"), dec, "expected counter decrement")
    for i in range(guard):
        r = rows[i]
        _check(r.tag in ("movz", "movn") or
               (r.tag == "orr" and r.fields[1] == r.fields[3] == 0 and r.fields[4] == 31),
               i, "unsupported entry initialization")
    steps = trace(rows)
    entry = steps[guard].before.regs
    _check(entry[c.reg] == Expr(c.reg+1), guard, "counter is not the original guard input")
    loads = [i for i in body[:-1] if steps[i].access is not None]
    _check(len(loads) == 1, head, "need one scalar element load")
    load, = loads
    cursor, size, lanes, displacement, _ = memory(rows[load])
    _check(len(lanes) == 1 and displacement == 0 and cursor < 31 and lanes[0] < 31,
           load, "need one element at the incoming cursor")
    element, = lanes
    origin = entry[cursor]
    _check(origin and origin.source == "root" and 1 <= origin.root <= 31
           and origin.width == 64 and not origin.off and not origin.stride,
           load, "missing entry pointer origin")
    _check(steps[load].access.ea == origin, load, "cursor changed before load")
    advance = [u for u in loop.updates if u.reg == cursor]
    _check(len(advance) == 1, load, "missing or repeated cursor update")
    inc, = advance
    _check(inc.word >= load and (inc.word == load or rows[inc.word].tag == "addImm")
           and loop.delta(cursor, load) == (0, size)
           and loop.delta(cursor, latch) == (size, size), load,
           "cursor stride or writeback disagrees with element width")
    other = [i for i in body[:-1] if i not in (load, dec, inc.word)]
    _check(len(other) == 1, head, "expected one accumulator update")
    update, = other
    op = rows[update]
    _check(update > load and op.tag in ("addShift", "eorShift", "orr", "andShift"),
           update, "expected an unshifted scalar reduction after the load")
    sf, shift, rm, amount, rn, acc = op.fields
    _check(sf and not shift and not amount and acc < 31 and
           len({acc, cursor, c.reg, element}) == 4 and {rn, rm} == {acc, element},
           update, "bad accumulator inputs, width or clobbered live register")
    init = _last(rows, guard, acc)
    value = entry[acc]
    _check(init is not None and value and value.source == "constant" and not value.stride,
           guard, "missing constant accumulator on the zero-trip path")
    _check(origin.root != c.reg+1, guard, "counter and input pointer share an origin")
    _check(all(not (writes(r) & {30, 31}) for r in rows), 0, "stack or return link changed")
    for i, r in enumerate(rows):
        _check(decode("listing", i, r.word, ALL_ENCODINGS) == r, i, "decoded row mismatch")
    # The trace can retain the wide source offset for a W-register copy.
    # Use the width of the reaching write before observing X at loop entry.
    initial = value.off % (1 << value.width)
    return LoopShape(guard, head, latch, loop.exit, c.reg, c.width, cursor,
                     origin.root-1, inc.step, load, element, acc, init, initial,
                     update, op.tag, dec, head, len(body), rows[guard].targets[0],
                     size, loop.guard_source, _last(rows, guard, cursor), body, c.step, c.limit)


def _gap(rows, head, latch, word, reason, kind="unsupported form"):
    accesses = []
    for i in range(head, latch):
        try:
            mem = memory(rows[i])
        except ValueError:
            continue
        if mem:
            reg, size, lanes, _, wb = mem
            accesses.append((i, reg, size*len(lanes), wb, rows[i].tag.startswith("st")))
    return Gap(word, reason, kind, head, latch, tuple(accesses))


def _comparison_guard(rows, head):
    # B.EQ on a full register compare is distinct from a length-zero test.
    for i in range(1, head):
        row = rows[i]
        if (row.tag == "condBranch" and row.fields[1] == 0
                and rows[i-1].tag == "subsShift" and rows[i-1].fields[-1] == 31):
            return i
    return None


def recognize(rows):
    """Return one binding or explicit diagnostics, including absent backedges."""
    rows = tuple(rows)
    edges = detect_back_edges(rows)
    if not edges:
        return (Gap(0, "no local backedge"),)
    if len(edges) != 1:
        return tuple(_gap(rows, head, latch, latch, "multiple backedges need separate path contracts")
                     for head, latch in edges)
    head, latch = edges[0]
    comparison = _comparison_guard(rows, head)
    if comparison is not None:
        return (_gap(rows, head, latch, comparison,
                     "register equality guard needs an end or count relation"),)
    try:
        return (_reduction(rows, head, latch),)
    except LoopGap as error:
        return (_gap(rows, head, latch, error.word, error.reason, error.kind),)
    except ValueError as error:
        return (_gap(rows, head, latch, head, str(error)),)
