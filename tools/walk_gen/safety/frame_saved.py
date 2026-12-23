# SPDX-License-Identifier: Apache-2.0
"""Definite entry-register identities at each instruction in a scalar leaf."""
from collections import deque
from dataclasses import dataclass

from .compose import Gap
from .frame import infer
from .transfer import memory, writes


@dataclass(frozen=True)
class Saved:
    # Each fact names an entry register. A present slot with value None
    # contains an initialized temporary of unknown origin.
    regs: dict[int, int]
    slots: dict[int, int | None]

    def meet(self, other):
        return Saved({r: src for r, src in self.regs.items() if other.regs.get(r) == src},
                     {p: src if other.slots[p] == src else None
                      for p, src in self.slots.items() if p in other.slots})


def _step(row, access, before):
    regs = {r: src for r, src in before.regs.items() if r not in writes(row)}
    slots = before.slots.copy()
    if access is not None:
        if access.width != 8:
            raise ValueError("scalar spill needs a full 64-bit lane")
        for j, r in enumerate(access.lanes):
            p = access.offset + 8*j
            if access.store:
                slots[p] = before.regs.get(r)
            elif p not in slots:
                raise ValueError(f"uninitialized stack slot at entry SP {p:+}")
            elif r != 31 and slots[p] is not None:
                regs[r] = slots[p]
    elif memory(row):
        raise ValueError("external access needs a separation proof")
    elif row.tag == "orr":
        sf, shift, rm, amount, rn, rd = row.fields
        if (sf, shift, amount, rn) == (1, 0, 0, 31) and rd != 31 and rm in before.regs:
            regs[rd] = before.regs[rm]
    return Saved(regs, slots)


def analyze(rows, declared=None):
    """Check all reachable returns after intersecting predecessor facts.

    A shallower successor discards deallocated slots. Reallocation cannot
    resurrect their contents. Any later back edge may invalidate a fact.
    """
    plan = infer(rows, declared)
    incoming = {0: Saved({r: r for r in range(31)}, {})}
    todo = deque([0])
    while todo:
        i = todo.popleft()
        row = rows[i]
        try:
            out = _step(row, plan.accesses.get(i), incoming[i])
        except ValueError as exc:
            raise Gap(i, row.tag, "spill", exc) from exc
        if row.tag == "ret":
            for r in range(18, 31):
                if out.regs.get(r) != r:
                    raise Gap(i, row.tag, "restore", f"x{r} missing its entry value")
        for j in row.targets:
            edge = Saved(out.regs, {p: v for p, v in out.slots.items() if p >= -plan.depth[j]})
            merged = incoming[j].meet(edge) if j in incoming else edge
            if incoming.get(j) != merged:
                incoming[j] = merged
                todo.append(j)
    return plan, incoming
