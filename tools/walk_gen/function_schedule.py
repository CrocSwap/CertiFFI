# SPDX-License-Identifier: Apache-2.0
"""Check declarative descriptions against a decoded kernel and its frame analysis."""
from dataclasses import dataclass
from .emit_block import split_basic_blocks
from .function_spec import FunctionSpec


@dataclass(frozen=True)
class Schedule:
    spec: FunctionSpec
    depth: int
    calls: tuple[tuple[int, str], ...]
    blocks: tuple
    returns: tuple[int, ...]


def schedules(kernel, starts, specs):
    """Consume the entry discharger's Kernel. Each call must agree with the
    decoded branch displacement as well as the relocation. Depth is validated
    by Kernel.depth over the transitive closure, rejecting recursive calls.
    """
    by_name = {}
    for spec in specs:
        name = spec.symbol
        if name in by_name or name not in kernel.rows:
            raise ValueError(f"{name}: duplicate or missing symbol")
        by_name[name] = spec
    result = {}
    for name, spec in by_name.items():
        rows = kernel.rows[name]
        if spec.frame != kernel.frames[name]:
            raise ValueError(f"{name}: frame disagrees with stack analysis")
        calls, heads, returns = [], set(), []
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
            elif row.flow in ("next", "jump", "branch"):
                successors = row.targets
            else:
                raise ValueError(f"{name}[{i}]: unsupported control transfer")
            for j in successors:
                if not 0 <= j < len(rows):
                    raise ValueError(f"{name}[{i}]: out-of-range successor {j}")
                if j <= i:
                    heads.add(j)
        if heads != {loop.head for loop in spec.loops}:
            raise ValueError(f"{name}: loop headers disagree with back edges {sorted(heads)}")
        if not returns:
            raise ValueError(f"{name}: missing return")
        result[name] = Schedule(spec, kernel.depth(name), tuple(calls),
                                tuple(split_basic_blocks(rows)), tuple(returns))
    return result
