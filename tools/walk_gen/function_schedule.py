# SPDX-License-Identifier: Apache-2.0
"""Check declarative descriptions against a decoded kernel and its frame analysis."""
from dataclasses import dataclass, replace
from functools import cached_property
from .emit_block import split_basic_blocks
from .function_spec import FunctionSpec


@dataclass(frozen=True)
class Schedule:
    spec: FunctionSpec
    depth: int
    calls: tuple[tuple[int, str], ...]
    blocks: tuple
    returns: tuple[int, ...]
    rows: tuple = ()

    @cached_property
    def bindings(self):
        from .loop_bindings import bind_regions
        return bind_regions(self, self.rows)

    def frame_reads(self, normal, restore):
        """Use the same SP-relative reads as the recorded coverage proof."""
        from .region_windows import _memory
        return {b.idx: restore if b.end in self.returns else normal for b in self.blocks
                if any(r.tag.startswith("ld") and _memory(r)[0] == 31
                       for r in self.rows[b.start:b.end])}

    def bind(self, rows):
        """Synthetic schedules can supply their listing at the point of use."""
        if not self.rows:
            return replace(self, rows=tuple(rows)).bindings
        if self.rows != tuple(rows):
            raise ValueError("schedule belongs to a different listing")
        return self.bindings


def _live(rows, edges, peak):
    """Compute the live save area at each BL, joining SP at loop headers."""
    work, seen = [(0, 0)], {}
    while work:
        i, depth = work.pop()
        if i in seen:
            if seen[i] != depth:
                raise ValueError(f"inconsistent SP at {i}")
            continue
        seen[i] = depth
        row = rows[i]
        tag, f = row.tag, row.fields
        if tag in ("subImm", "addImm") and f[1] == 31:
            if f[:3] != (1, 31, 31):
                raise ValueError("unsupported SP write")
            depth += (1 if tag == "subImm" else -1) * (f[3] << (12 * f[4]))
        elif tag in ("stpPre", "stpPost", "ldpPost", "ldpPre") and f[3] == 31:
            depth -= (8 if f[0] else 4) * (f[1] if f[1] < 64 else f[1] - 128)
        elif tag in ("strbPost", "ldrbPost", "ldrhPost", "ldrsbPost", "ldrshPost", "ldrswPost") and f[-2] == 31:
            raise ValueError("unsupported SP writeback")
        if depth < 0 or depth > peak or depth % 16:
            raise ValueError(f"bad SP at {i}")
        work.extend((j, depth) for j in edges[i])
    return seen


def schedules(kernel, starts, specs):
    """Consume the entry discharger's Kernel. Each call must agree with the
    decoded branch displacement as well as the relocation. Depth is validated
    using live caller SP over the transitive closure, rejecting recursive calls.
    """
    by_name = {}
    for spec in specs:
        name = spec.symbol
        if name in by_name or name not in kernel.rows:
            raise ValueError(f"{name}: duplicate or missing symbol")
        by_name[name] = spec
    result, live = {}, {}
    for name, spec in by_name.items():
        rows = kernel.rows[name]
        if spec.frame != kernel.frames[name]:
            raise ValueError(f"{name}: frame disagrees with stack analysis")
        calls, heads, returns = [], set(), []
        edges = {}
        for i, row in enumerate(rows):
            if row.flow == "call":
                child = kernel.edges[name, i]
                if child not in by_name or starts[name] + 4 * row.targets[0] != starts[child]:
                    raise ValueError(f"{name}[{i}]: missing or inconsistent call target {child}")
                calls.append((i, child))
                successors = row.targets[1:]
            elif row.tag == "ret":
                returns.append(i)
                successors = ()
            elif row.tag == "sb" and i == len(rows)-1 and i and rows[i-1].tag == "ret":
                # Trailing speculation barrier is outside the returning path.
                successors = ()
            elif row.flow in ("next", "jump", "branch"):
                successors = row.targets
            else:
                raise ValueError(f"{name}[{i}]: unsupported control transfer")
            edges[i] = successors
            for j in successors:
                if not 0 <= j < len(rows):
                    raise ValueError(f"{name}[{i}]: out-of-range successor {j}")
                if j <= i:
                    heads.add(j)
        if heads != {loop.head for loop in spec.loops}:
            raise ValueError(f"{name}: loop headers disagree with back edges {sorted(heads)}")
        if not returns:
            raise ValueError(f"{name}: missing return")
        live[name] = _live(rows, edges, spec.frame)
        if any(i not in live[name] for i, _ in calls) or any(
                rows[i].tag != "ret" and not edges[i] for i in live[name]):
            raise ValueError(f"{name}: unreachable call or reachable fallthrough")
        result[name] = Schedule(spec, spec.frame, tuple(calls),
                                tuple(split_basic_blocks(rows)), tuple(returns), tuple(rows))

    depths = {}

    def depth(name, path):
        if name in depths:
            return depths[name]
        if name in path:
            raise ValueError("recursive call")
        plan = result[name]
        children = [live[name][pc] + depth(child, path + (name,)) for pc, child in plan.calls]
        depths[name] = max([plan.spec.frame, *children])
        return depths[name]

    return {n: replace(p, depth=depth(n, ())) for n, p in result.items()}
