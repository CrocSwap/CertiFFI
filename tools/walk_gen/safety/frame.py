# SPDX-License-Identifier: Apache-2.0
"""Infer constant SP displacements from decoded leaf control flow.

Depth counts bytes below entry SP. Access offsets are signed displacements
from entry SP, independent of the current depth. Initialization and saved
values are separate obligations, not implied by an in-bounds address.
"""
from collections import deque
from dataclasses import dataclass

from .compose import Gap
from .step_table import TABLE
from .transfer import memory


@dataclass(frozen=True)
class Access:
    offset: int
    width: int
    lanes: tuple[int, ...]
    store: bool
    depth: int
    bound: object | None = None


@dataclass(frozen=True)
class Frame:
    size: int
    depth: dict[int, int]
    accesses: dict[int, Access]


def _effect(rows, i, before, index_bound):
    row = rows[i]
    tag, f = row.tag, row.fields
    info = TABLE.get(tag)
    if info is None or info.mode in ("call", "system"):
        raise ValueError("unsupported leaf instruction")
    mem = memory(row)
    if info.mode == "memory" and mem is None:
        raise ValueError("unknown memory effect")
    if mem and mem[0] == 31:
        _, width, lanes, disp, wb = mem
        if disp is None:
            if index_bound is None:
                raise ValueError("only the two-slot fill and lookup listing is supported for an indexed SP access")
            if (tag not in ("ldrReg", "strReg") or
                    f[0] != 1 or f[1] == 31 or f[2:5] != (3, 1, 31)):
                raise ValueError("indexed SP access needs a bound")
            bound = index_bound(rows, i)
            if (bound.reg != f[1] or type(bound.count) is not int or
                    not 0 < bound.count * width <= before):
                raise ValueError("indexed access outside live frame")
            return before, Access(-before, width, lanes, tag == "strReg", before, bound)
        after = before - (wb or 0)
        live = after if tag.endswith("Pre") else before
        offset = disp - before
        if offset < -live or offset + width * len(lanes) > 0:
            raise ValueError("access outside live frame")
        if offset % width:
            raise ValueError("misaligned stack lane")
        return after, Access(offset, width, lanes, tag.startswith("st"), live)
    if tag in ("addImm", "subImm") and f[:3] == (1, 31, 31):
        amount = f[3] << (12 * f[4])
        return before + (amount if tag == "subImm" else -amount), None
    if 31 in info.writes(row, mem) or 31 in info.reads(row, mem):
        raise ValueError("dynamic SP or escaping stack address")
    return before, None


def infer(rows, declared=None, *, index_bound=None):
    """Require a unique incoming depth on every reachable edge, including latches."""
    if not rows:
        raise Gap(0, "entry", "frame", "empty listing")
    if declared is not None and (type(declared) is not int or declared < 0 or declared % 16):
        raise Gap(0, "entry", "frame", "expected frame size in multiples of 16 bytes")
    depth, accesses = {0: 0}, {}
    todo = deque([0])
    returned = False
    while todo:
        i = todo.popleft()
        row = rows[i]
        if row is None:
            raise Gap(i, "?", "frame", "missing instruction")
        try:
            after, access = _effect(rows, i, depth[i], index_bound)
        except ValueError as exc:
            raise Gap(i, row.tag, "frame", exc) from exc
        if after < 0 or after % 16:
            raise Gap(i, row.tag, "frame", "SP above entry or misaligned")
        if declared is not None and after > declared:
            raise Gap(i, row.tag, "frame", f"depth {after} exceeds frame {declared}")
        if access is not None:
            accesses[i] = access
        if row.tag == "ret":
            if row.fields != (30,) or after:
                raise Gap(i, row.tag, "frame", "expected RET X30 with entry SP")
            returned = True
            continue
        if len(row.targets) != {"next": 1, "jump": 1, "branch": 2}.get(row.flow):
            raise Gap(i, row.tag, "frame", "unresolved control transfer")
        for j in row.targets:
            if not 0 <= j < len(rows):
                raise Gap(i, row.tag, "frame", f"target {j} outside listing")
            if j not in depth:
                depth[j] = after
                todo.append(j)
            elif depth[j] != after:
                raise Gap(i, row.tag, "frame",
                          f"join at word {j} has depths {depth[j]} and {after}")
    if not returned:
        raise Gap(0, "entry", "frame", "no reachable return")
    size = max(depth.values())
    if declared is not None and size != declared:
        raise Gap(0, "entry", "frame", f"inferred {size} bytes, declared {declared}")
    return Frame(size, depth, accesses)
