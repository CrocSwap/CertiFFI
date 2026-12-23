# SPDX-License-Identifier: Apache-2.0
"""Find a counted fill whose prefix survives through an indexed load."""
from . import frame, local_array
from .local_values import fill_value
from .loop_skeleton import Unsupported


def reaching_fill(rows, word):
    """Require one filling exit on all paths, with no intervening alias.

    Initialized cells alone do not justify using the original fill function.
    Walk backwards to the first overlapping write on each path. Only a
    fallthrough from a counted latch establishes a complete prefix.
    """
    layout = frame.infer(rows, index_bound=local_array.index_bound)
    plan = local_array.infer_locals(rows, layout)
    read = plan.sites.get(word) if plan else None
    if read is None or read.store or read.bound is None:
        raise Unsupported(f"word {word}: expected indexed local read")

    incoming = {i: [] for i in plan.before}
    exits = {}
    for i in incoming:
        for j in rows[i].targets:
            incoming[j].append(i)
        site = plan.sites.get(i)
        if site and site.store and site.bound and site.bound.latch is not None:
            exits[site.bound.latch] = i

    pending = [word]
    seen = set()
    sources = set()
    while pending:
        j = pending.pop()
        if j in seen:
            continue
        seen.add(j)
        if j == 0:
            raise Unsupported(f"word {word}: path without counted fill")
        for i in incoming[j]:
            if i in exits and j == i + 1:
                fill = plan.sites[exits[i]]
                if fill.first == read.first and read.last <= fill.last:
                    sources.add(exits[i])
                    continue
            site = plan.sites.get(i)
            if site and site.store and site.first <= read.last and read.first <= site.last:
                raise Unsupported(f"word {word}: possible overwrite at word {i}")
            pending.append(i)
    if len(sources) != 1:
        raise Unsupported(f"word {word}: no unique counted fill")
    return fill_value(rows, plan, sources.pop())
