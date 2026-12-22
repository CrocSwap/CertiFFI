# SPDX-License-Identifier: Apache-2.0
"""Infer candidates for counted, single-entry loop regions.

The head is iteration zero. A use at word w sees the writes strictly
before w, never the writeback of w itself. The exit has no live index.
The caller must prove initial values, child effects, recurrence and bounds.
"""
from dataclasses import dataclass

from ..emit_walk import detect_back_edges, is_serial_loops
from .transfer import memory, writes, writes_flags


class LoopGap(ValueError):
    def __init__(self, word, reason, kind="unsupported form"):
        self.word = word
        self.reason = reason
        self.kind = kind
        super().__init__(f"word {word}: {kind}: {reason}")


@dataclass(frozen=True)
class Update:
    reg: int
    word: int
    step: int
    width: int


@dataclass(frozen=True)
class Counter:
    reg: int
    width: int
    step: int
    limit: int
    test: int
    start: int | None


@dataclass(frozen=True)
class AffineLoop:
    head: int
    latch: int
    guard: int | None
    calls: tuple[int, ...]
    counter: Counter
    count: int | None
    updates: tuple[Update, ...]
    invalidated: tuple[tuple[int, int], ...]

    # The CBZ input may be copied into the live counter on the taken body path.
    guard_source: int | None = None

    @property
    def exit(self):
        return self.latch + 1

    def delta(self, reg, word):
        """Relative to the first head. Suitable only for X registers and SP."""
        if not self.head <= word <= self.latch or not 0 <= reg <= 31:
            raise LoopGap(word, "cursor outside the loop body", "contradiction")
        for dst, at in self.invalidated:
            if dst == reg:
                raise LoopGap(at, f"non-affine or clobbered register {reg} needed at {word}")
        adjustment = stride = 0
        for u in self.updates:
            if u.reg == reg:
                if u.width != 64:
                    raise LoopGap(u.word, f"truncated cursor {reg}")
                stride += u.step
                if u.word < word:
                    adjustment += u.step
        return adjustment, stride

    def check_cursor(self, reg, word, adjustment, stride):
        actual = self.delta(reg, word)
        if actual != (adjustment, stride):
            raise LoopGap(word, f"stale cursor {reg}: derived {actual}, requested "
                          f"{(adjustment, stride)}", "contradiction")


_IMMEDIATE = {"addImm", "subImm", "addsImm", "subsImm"}


def _immediate(row):
    return row.fields[3] << (12 * row.fields[4])


def _update(row, word):
    f = row.fields
    if row.tag in _IMMEDIATE and f[1] == f[2] and f[1] < 31:
        k = _immediate(row)
        return Update(f[1], word, -k if row.tag.startswith("sub") else k, 64 if f[0] else 32)
    # The same operand projection feeds the access checker and recurrence.
    mem = memory(row)
    if mem is not None and mem[-1] is not None:
        return Update(mem[0], word, mem[-1], 64)
    return None


def _guard(rows, start, head, latch):
    """Reject paths that jump over initialization or enter a body midway."""
    guard = None
    for i in range(start, latch):
        r = rows[i]
        if r.flow == "call" and r.targets[1:] == (i+1,):
            continue
        if r.flow == "next" and r.targets == (i+1,):
            continue
        if (i in (head-2, head-1) and r.tag == "cbz" and r.targets == (latch+1, i+1)
                and guard is None):
            guard = i
            continue
        raise LoopGap(i, "nonlinear entry or early exit")
    return guard


def _changes(rows, word, preserves):
    row = rows[word]
    if row.flow == "call" and word not in preserves:
        raise LoopGap(word, "missing child preservation summary", "missing evidence")
    try:
        return writes(row, preserved=preserves.get(word, ()))
    except ValueError as err:
        raise LoopGap(word, str(err)) from err


def _test(rows, head, latch):
    branch = rows[latch]
    if branch.tag == "cbnz":
        sf, _, reg = branch.fields
        return reg, (64 if sf else 32), 0, latch
    if branch.tag != "condBranch" or branch.fields[1] != 1:
        raise LoopGap(latch, "expected a nonzero or not-equal back edge")
    for i in range(latch-1, head-1, -1):
        row = rows[i]
        if row.flow == "call":
            raise LoopGap(i, "child may invalidate the loop test")
        if writes_flags(row):
            if row.tag != "subsImm":
                raise LoopGap(i, "unsupported loop flag producer")
            sf, dst, src, _, _ = row.fields
            if dst == 31:
                return src, (64 if sf else 32), _immediate(row), i
            if dst == src:
                return src, (64 if sf else 32), 0, i
            raise LoopGap(i, "test does not update its source")
    raise LoopGap(latch, "missing loop flag producer", "missing evidence")


def _initial(rows, start, head, reg, width, preserves):
    for i in range(head-1, start-1, -1):
        if reg not in _changes(rows, i, preserves):
            continue
        row = rows[i]
        if row.tag != "movz":
            return None
        sf, shift, value, _ = row.fields
        if not sf and shift > 1:
            raise LoopGap(i, "invalid immediate width")
        return (value << (16 * shift)) % (1 << width)
    return None


def _counter(rows, start, head, latch, guard, preserves, updates, invalid):
    reg, width, limit, test = _test(rows, head, latch)
    if reg == 31:
        raise LoopGap(test, "expected a register counter")
    for dst, i in invalid:
        if dst == reg:
            raise LoopGap(i, f"counter {reg} clobbered")
    changes = [u for u in updates if u.reg == reg]
    if len(changes) != 1:
        raise LoopGap(test, f"expected one update of counter {reg}")
    u, = changes
    if u.width != width or u.word > test or not u.step:
        raise LoopGap(u.word, "invalid counter width, update order or zero step")
    if guard is not None:
        sf, _, src = rows[guard].fields
        if src == 31 or (64 if sf else 32) != width or limit:
            raise LoopGap(guard, "guard does not match the counter test")
        if guard == head-2:
            move = rows[head-1]
            if move.tag != "orr" or move.fields != (sf, 0, src, 0, 31, reg):
                raise LoopGap(head-1, "expected an exact copy of the guard register")
        elif src != reg:
            raise LoopGap(guard, "guard does not match the counter test")
    initial = _initial(rows, start, head, reg, width, preserves)
    count = None
    if initial is not None:
        count, rem = divmod(limit - initial, u.step)
        if rem or count < 0 or (count == 0 and guard is None):
            raise LoopGap(test, "counter cannot reach its limit without wrap", "contradiction")
    elif guard is None or u.step != -1:
        raise LoopGap(test, "need a fixed start or a guarded unit countdown", "missing evidence")
    return Counter(reg, width, u.step, limit, test, initial), count


def infer_loops(rows, *, preserves):
    """Derive candidate recurrences on linear bodies with explicit child effects."""
    loops = detect_back_edges(rows)
    if not loops:
        return ()
    if not is_serial_loops(loops, len(rows)):
        raise LoopGap(loops[0][0], "overlapping loop or missing exit")
    start = 0
    result = []
    for head, latch in loops:
        if rows[latch].targets != (head, latch+1):
            raise LoopGap(latch, "expected a fall-through exit")
        guard = _guard(rows, start, head, latch)
        calls, updates, invalid = [], [], []
        for i in range(head, latch):
            row = rows[i]
            if row.flow == "call":
                calls.append(i)
            changes = _changes(rows, i, preserves)
            u = _update(row, i)
            if u is not None:
                if u.reg not in changes:
                    raise LoopGap(i, "writeback missing from transfer", "contradiction")
                updates.append(u)
            invalid.extend((reg, i) for reg in sorted(changes) if u is None or reg != u.reg)
        counter, count = _counter(rows, start, head, latch, guard, preserves, updates, invalid)
        result.append(AffineLoop(head, latch, guard, tuple(calls), counter, count,
                                 tuple(updates), tuple(invalid),
                                 None if guard is None else rows[guard].fields[2]))
        start = latch + 1
    return tuple(result)
