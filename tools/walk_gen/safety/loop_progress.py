# SPDX-License-Identifier: Apache-2.0
"""Proof terms for a loop crossing multiple generated basic blocks."""
from .assembly import _term
from .loop import LoopGap
from .transfer import writes


def guard_count(row, loop, snap):
    """Use the pre-CBZ snapshot, never the uninitialized counter copy."""
    if (loop.guard_source is None or loop.count is not None or row["count"] is not None
            or row["word"] not in loop.calls
            or row.get("countWord") != loop.guard or row.get("countReg") != loop.guard_source
            or row.get("countWidth") != loop.counter.width):
        raise LoopGap(loop.head, "stale symbolic count binding", "contradiction")
    value = f"{_term(snap)}.g[{loop.guard_source}]"
    if loop.counter.width == 32:
        value = f"(BitVec.setWidth 32 {value})"
    return value + ".toNat"


def _local_add(eq, word, reg, src):
    if not eq.start < word <= len(eq.rows):
        raise LoopGap(word, "update outside block")
    for k in range(word-1, eq.start-1, -1):
        r = eq.rows[k]
        if reg not in writes(r):
            continue
        if r.tag != "addImm" or r.fields[:3] != (1, reg, src):
            break
        if any(src in writes(row) for row in eq.rows[eq.start:k]):
            break
        return r.fields[3] << (12*r.fields[4])
    raise LoopGap(word, "expected one local immediate addition")


def increase(loop, eq, before, *, index="i", bound="inRange"):
    """Bind the CMP input to the pre-increment counter via a local ADD."""
    c = loop.counter
    if (c.width != 64 or c.step <= 0 or c.start is None or loop.count is None
            or c.start + loop.count*c.step != c.limit or c.limit >= 1 << 64):
        raise LoopGap(c.test, "expected a bounded 64-bit count-up")
    if _local_add(eq, c.test, c.reg, c.reg) != c.step:
        raise LoopGap(c.test, "counter increment not local to flag block")
    return (f"(Loop.increase {c.start} {c.step} {loop.count} {_term(index)} "
            f"{_term(bound)} (by decide +kernel) {_term(before)} {eq.local_eq(c.test, c.reg)})")


def advance(loop, eq, reg, before):
    """At the latch the updated cursor points at the next iteration."""
    delta, stride = loop.delta(reg, loop.latch)
    if delta != stride or stride <= 0 or _local_add(eq, loop.latch, reg, reg) != stride:
        raise LoopGap(loop.latch, "expected one local positive cursor increment")
    return f"(Loop.advance {_term(before)} {eq.local_eq(loop.latch, reg)})"


def stack_arg(eq, word, reg, before):
    """Compose a local SP immediate with the entry-to-block SP equality."""
    off = _local_add(eq, word, reg, 31)
    return (f"(by have stepEq := {eq.local_eq(word, reg)}; "
            f"have shifted := Loop.offset {off} {_term(before)} stepEq; exact shifted)")
