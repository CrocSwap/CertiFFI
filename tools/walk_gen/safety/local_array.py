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
class Site:
    first: int
    last: int  # inclusive
    store: bool
    whole: bool


@dataclass(frozen=True)
class Plan:
    array: Array
    sites: dict[int, Site]
    before: dict[int, frozenset[int]]

    def prefix(self, word):
        end = 0
        while end in self.before[word]:
            end += 1
        return end


def _site(i, access, array):
    start = access.offset + array.back
    stop = start + access.width * len(access.lanes)
    if stop <= 0 or start >= array.count * 8:
        return None
    if start < 0 or stop > array.count * 8:
        raise Unsupported(f"word {i}: access crosses local array boundary")
    whole = access.width == 8 and start % 8 == 0
    if not whole and not access.store:
        raise Unsupported(f"word {i}: local read needs aligned 64-bit lanes")
    return Site(start // 8, (stop - 1) // 8, access.store, whole)


def analyze(rows, frame, array):
    """Use frame.infer's reachable CFG and pre/post-adjusted addresses."""
    from .frame import infer

    if frame != infer(rows):
        raise Unsupported("local array frame disagrees with listing")
    if array.back > frame.size:
        raise Unsupported("local array outside frame")
    sites = {}
    for i, access in frame.accesses.items():
        site = _site(i, access, array)
        if site is not None:
            sites[i] = site

    before = {0: frozenset()}
    pending = deque([0])
    while pending:
        i = pending.popleft()
        live = before[i]
        site = sites.get(i)
        if site is not None:
            cells = range(site.first, site.last + 1)
            if site.store:
                live = live.union(cells) if site.whole else live.difference(cells)
            elif not live.issuperset(cells):
                # Incoming sets only shrink, so an early failure is definitive.
                raise Unsupported(f"word {i}: uninitialized local array read")
        for j in rows[i].targets:
            # A pop ends the lifetime even when a later push reuses the bytes.
            edge = frozenset(k for k in live if array.back - 8*k <= frame.depth[j])
            merged = edge if j not in before else edge & before[j]
            if before.get(j) != merged:
                before[j] = merged
                pending.append(j)
    return Plan(array, sites, before)
