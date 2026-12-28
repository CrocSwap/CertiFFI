# SPDX-License-Identifier: Apache-2.0
"""A warning, for `listing` and `paths`: two loads or stores through one unchanged pointer ask for alignments that no
address has together, for example a halfword at x0 + 6 and one at x0 + 9. It refuses nothing. It can miss a case: it
follows only the pointer itself and copies by `mov`, and it stops at a call and at an instruction without a name."""
from math import gcd

from .vectors import entry_of, is_vector, memory


def still(row, regs):
    """The registers among `regs` that hold the pointer after this instruction, too, and a new copy of it."""
    if is_vector(row):          # the forms that have a name write no ordinary register
        return regs
    if row.tag in ("bl", "blr", "br") or entry_of(row) is None:
        return frozenset()
    kept = regs - entry_of(row).writes(row, memory(row))
    if row.tag == "orr":        # mov xD, xM is orr xD, xzr, xM; register 31 is xzr here, and sp in `regs`
        wide, shift, m, by, n, d = row.fields
        if (wide, shift, by, n) == (1, 0, 0, 31) and m != 31 and d != 31 and m in regs:
            return kept | {d}
    return kept


def warnings(rows, loose, droppable, used=None):
    """One line for such a pair, and no access in two lines. `loose`: loads without a condition. `droppable`: the tags that --any-address takes.
    `used`: only ways through these instructions."""
    needs = {}
    for i, row in enumerate(rows):
        access = None if row is None or i in loose or is_vector(row) else memory(row)
        if access and access[3] is not None and (align := 16 if row.tag == "stpPre" else access[1]) > 1:
            needs[i] = access[0], access[3], align
    lines, named = [], set()
    for i, (base, a, m) in needs.items():
        todo, seen = [(i, frozenset((base,)))], set()
        while todo and i not in named:
            at, regs = here = todo.pop()
            if here in seen or not 0 <= at < len(rows) or rows[at] is None or (used is not None and at not in used):
                continue
            seen.add(here)
            if at in needs and needs[at][0] in regs:
                other, b, n = needs[at]
                if (a - b) % gcd(m, n) and at not in named:
                    named |= {i, at}
                    lines.append(say(rows, droppable, (i, base, a, m), (at, other, b, n)))
            if regs := still(rows[at], regs):
                todo += [(to, regs) for to in rows[at].targets]
    return lines


def say(rows, droppable, *two):
    name = lambda base, by: ("sp" if base == 31 else f"x{base}") + (f" + {by}" if by > 0 else f" - {-by}" if by else "")
    first, second = (f"instruction {i} needs {name(base, by)} to be a multiple of {size}" for i, base, by, size in two)
    i, j = two[0][0], two[1][0]
    # On the stack --any-address is no way out: SP is a multiple of 16 at each access there.
    can = [k for k in (i, j) if rows[k].tag in droppable and two[0][1] != 31]
    drop = f" Give --any-address {can[0]} to listing, paths and check." if can else ""
    return (f"WARNING: {first}, and {second}. No call that goes from {i} to {j} with this pointer unchanged meets both, "
            f"so that way can't be proved with these files.{drop}")
