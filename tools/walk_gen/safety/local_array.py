# SPDX-License-Identifier: Apache-2.0
"""Plan local word accesses from a checked frame. Lean discharges the reads.

An Array describes layout only. Neither the caller nor the layout supplies
initial contents. Each reachable edge carries the cells still known written.
"""
from collections import deque
from dataclasses import dataclass

from .loop_skeleton import Unsupported


@dataclass(frozen=True)
class Array:
    back: int  # bytes from entry SP down to element zero
    count: int

    def __post_init__(self):
        if self.back % 8 or not 0 < self.count * 8 <= self.back:
            raise Unsupported("local array needs aligned words below entry SP")


@dataclass(frozen=True)
class Bound:
    reg: int
    count: int  # exclusive upper bound
    source: int
    latch: int | None = None


def index_bound(rows, i):
    """Recognize an immediate mask or one canonical counted access loop.

    The loop has exactly one access, an increment, CMP and B.NE. No alternate
    entry may skip initialization or the increment. Its exit has visited
    every index once. A mask makes no such promise.
    """
    from .scalar_value import mask_value

    def reject():
        raise Unsupported(f"word {i}: unsupported local array index")

    row = rows[i]
    if row.tag not in ("ldrReg", "strReg") or i == 0:
        reject()
    sf, reg, option, scale, base, dest = row.fields
    if (sf, option, scale, base) != (1, 3, 1, 31) or reg == 31:
        reject()
    source = rows[i-1]
    pred = {j: set() for j in range(i, i+4)}
    for j, r in enumerate(rows):
        for target in r.targets:
            if target in pred:
                pred[target].add(j)
    if source.tag == "andImm" and pred[i] == {i-1}:
        width, n, rotate, s, _, rd = source.fields
        if rd != reg:
            reject()
        return Bound(reg, mask_value(width, n, rotate, s) + 1, i-1)
    if (source.tag != "movz" or source.fields != (1, 0, 0, reg)
            or i+3 >= len(rows) or pred[i] != {i-1, i+3}
            or any(pred[j] != {j-1} for j in range(i+1, i+4))
            or (row.tag == "ldrReg" and reg == dest)):
        reject()
    inc, cmp, branch = rows[i+1:i+4]
    if (inc.tag != "addImm" or inc.fields != (1, reg, reg, 1, 0)
            or cmp.tag != "subsImm" or cmp.fields[:3] != (1, 31, reg)
            or cmp.fields[4] or not cmp.fields[3]
            or branch.tag != "condBranch" or branch.fields[1] != 1
            or branch.targets != (i, i+4)):
        reject()
    return Bound(reg, cmp.fields[3], i-1, i+3)


@dataclass(frozen=True)
class Site:
    first: int
    last: int  # inclusive
    store: bool
    whole: bool
    bound: Bound | None


@dataclass(frozen=True)
class Plan:
    array: Array
    sites: dict[int, Site]
    before: dict[int, frozenset[int]]

    def offsets(self, word):
        """Entry-SP offsets that this instruction can touch."""
        site = self.sites[word]
        return range(8 * site.first - self.array.back,
                     8 * (site.last + 1) - self.array.back, 8)

    def slot_facts(self, word, slots):
        """Keep scalar origins only for definitely initialized cells.

        The fallthrough of a filling loop can establish initialized words
        without knowing their entry-register identities. Preserve unrelated
        scalar facts outside this array.
        """
        lo = -self.array.back
        hi = lo + 8 * self.array.count
        result = {p: v for p, v in slots.items() if p < lo or p >= hi}
        for cell in self.before[word]:
            p = lo + 8 * cell
            result[p] = slots.get(p)
        return result

    def prefix(self, word):
        end = 0
        while end in self.before[word]:
            end += 1
        return end


def _site(i, access, array):
    start = access.offset + array.back
    bound = access.bound
    stop = start + access.width * (bound.count if bound else len(access.lanes))
    if stop <= 0 or start >= array.count * 8:
        return None
    if start < 0 or stop > array.count * 8:
        raise Unsupported(f"word {i}: access crosses local array boundary")
    whole = access.width == 8 and start % 8 == 0
    if not whole and not access.store:
        raise Unsupported(f"word {i}: local read needs aligned 64-bit lanes")
    return Site(start // 8, (stop - 1) // 8, access.store, whole, bound)


def analyze(rows, frame, array):
    """Use frame.infer's reachable CFG and pre/post-adjusted addresses."""
    from .frame import infer

    if frame != infer(rows, index_bound=index_bound):
        raise Unsupported("local array frame disagrees with listing")
    if array.back > frame.size:
        raise Unsupported("local array outside frame")
    sites = {}
    fills = {}
    for i, access in frame.accesses.items():
        site = _site(i, access, array)
        if site is not None:
            sites[i] = site
            if site.store and site.bound and site.bound.latch is not None:
                fills[site.bound.latch] = range(site.first, site.last + 1)

    before = {0: frozenset()}
    pending = deque([0])
    while pending:
        i = pending.popleft()
        live = before[i]
        site = sites.get(i)
        if site is not None:
            cells = range(site.first, site.last + 1)
            if site.store:
                if not site.whole:
                    live = live.difference(cells)
                elif site.bound is None or site.bound.count == 1:
                    live = live.union(cells)
                # One indexed store cannot initialize every possible target.
            elif not live.issuperset(cells):
                # Incoming sets only shrink, so an early failure is definitive.
                raise Unsupported(f"word {i}: uninitialized local array read")
        for j in rows[i].targets:
            # A pop ends the lifetime even when a later push reuses the bytes.
            edge = frozenset(k for k in live if array.back - 8*k <= frame.depth[j])
            if i in fills and j == i + 1:
                # The recognized latch falls through after visiting every cell.
                edge = edge.union(fills[i])
            merged = edge if j not in before else edge & before[j]
            if before.get(j) != merged:
                before[j] = merged
                pending.append(j)
    return Plan(array, sites, before)


def infer_locals(rows, frame):
    """Treat a leaf's stack words as one sparse layout for indexed accesses.

    SP changes select different subranges. The transfer checks each live
    allocation and never creates facts for untouched words.
    """
    if not any(a.bound is not None for a in frame.accesses.values()):
        return None
    return analyze(rows, frame, Array(frame.size, frame.size // 8))
