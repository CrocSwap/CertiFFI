# SPDX-License-Identifier: Apache-2.0
"""AArch64 comparison predicates and candidate non-wrapping trip counts.

The arithmetic model is for planning. Recording still needs proofs of the
reaching operands, the branch decision and the memory extent at every visit.
"""
from dataclasses import dataclass


# For register bounds, CMP end, cursor with HI/LS denotes the same
# unsigned comparison as CMP cursor, end with LO/HS. Keep CMP immediates
# (notably the old-count HI test) and the decoded register order intact.
REVERSED_ORDER = {8: 3, 9: 2}


def cursor_order(condition, left, right):
    """Orient an unsigned register comparison for induction analysis only."""
    if right is not None and condition in REVERSED_ORDER:
        return REVERSED_ORDER[condition], right, left
    return condition, left, right


@dataclass(frozen=True)
class Guard:
    width: int
    condition: int
    taken: bool

    def __post_init__(self):
        if self.width not in (32, 64) or not 0 <= self.condition < 16:
            raise ValueError("invalid comparison width or condition")

    def accepts(self, left, right):
        """Evaluate SUBS flags in operand width, including signed overflow."""
        mod = 1 << self.width
        sign = mod >> 1
        a, b = left % mod, right % mod
        diff = (a - b) % mod
        n, z, c = diff >= sign, diff == 0, a >= b
        v = bool((a ^ b) & (diff ^ a) & sign)
        pair = self.condition >> 1
        result = (z, c, n, v, c and not z, n == v, n == v and not z, True)[pair]
        if pair != 7 and self.condition & 1:
            result = not result
        return result == self.taken

    def first_false(self, origin, stride, bound, *, signed=False, reverse=False):
        """First rejected visit of origin + i*stride without wrapping.

        In either operand order NZCV can change only at the sign boundary,
        equality, or a change of the sign of the modular difference. Test
        both sides of each crossing, including equality on a single visit.
        """
        mod = 1 << self.width
        half = mod >> 1
        lo = -half if signed else 0
        hi = lo + mod - 1
        if not lo <= origin <= hi or not lo <= bound <= hi:
            raise ValueError("operand outside the selected range")
        candidates = {0}
        if stride:
            for edge in (0, half, -half, bound, bound + half, bound - half):
                q = (edge - origin) // stride
                candidates.update((q, q+1))
        for visit in sorted(candidates):
            x = origin + stride * visit
            if visit >= 0 and lo <= x <= hi:
                a, b = (bound, x) if reverse else (x, bound)
                if not self.accepts(a, b):
                    return visit
        raise ValueError("no exit established before wrap")


@dataclass(frozen=True)
class Comparison:
    producer: int
    left: int
    right: int | None
    immediate: int | None
    width: int
    condition: int

    def edge(self, taken):
        return Guard(self.width, self.condition, taken)


def comparison(rows, path, branch):
    """Resolve the comparison reaching this branch, never an earlier data test."""
    from .transfer import writes_flags
    row = rows[branch]
    if row.tag in ("cbz", "cbnz"):
        sf, _, reg = row.fields
        return Comparison(branch, reg, None, 0, 32 << sf, int(row.tag == "cbnz"))
    if row.tag != "condBranch":
        return None
    for i in reversed(path[:path.index(branch)]):
        src = rows[i]
        if not writes_flags(src):
            continue
        f = src.fields
        if src.tag == "subsImm":
            sf, rd, rn, imm, shift = f
            if rd in (31, rn):
                value = (imm << (12 * shift)) if rd == 31 else 0
                # Only Z is equivalent to comparing the updated result with zero.
                if rd != 31 and row.fields[1] not in (0, 1):
                    return None
                return Comparison(i, rn, None, value, 32 << sf, row.fields[1])
        if src.tag == "subsShift" and f[1] == f[3] == 0 and f[-1] == 31:
            return Comparison(i, f[4], f[2], None, 32 << f[0], row.fields[1])
        break
    return None
