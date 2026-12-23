# SPDX-License-Identifier: Apache-2.0
"""Candidate bindings for a value loop. Machine correspondence is a proof obligation."""
from dataclasses import dataclass
from types import SimpleNamespace

from . import loop_paths, loop_skeleton
from .loop_skeleton import Unsupported
from .step_table import TABLE
from .transfer import memory, writes


@dataclass(frozen=True)
class Binding:
    head: int
    paths: tuple[loop_paths.Path, ...]
    carried: tuple[int, ...]
    stable: tuple[int, ...]


def bind(rows, result):
    """Read before write on *any* outgoing path includes the return-only uses.

    A conditional write still carries a value when the other arm leaves it
    untouched. Order by the reaching setup definition, then first read.
    Never use the author's spelling or the physical register number to
    distinguish two otherwise ambiguous inputs.
    """
    head, setup, _, _, _ = loop_skeleton.region(rows)
    paths = loop_paths.paths(rows, SimpleNamespace(head=head))
    live, changed = {}, set()
    for path in paths:
        if path.kind not in ("back", "exit"):
            continue
        defined = set()
        for i in path.words:
            row = rows[i]
            info = TABLE.get(row.tag)
            if not info:
                raise Unsupported(f"unknown register effects at word {i}")
            used = info.reads(row, memory(row)) if row.tag != "ret" else {result}
            for r in used - defined:
                live.setdefault(r, i)
            defined.update(writes(row))
        if path.kind == "back":
            changed.update(defined)
    origins = {r: k for k, i in enumerate(setup) for r in writes(rows[i])}
    carried = live.keys() & changed
    keys = {r: (origins.get(r, len(setup)), live[r]) for r in carried}
    if len(set(keys.values())) != len(keys):
        raise Unsupported("ambiguous loop inputs with simultaneous first use")
    if not carried:
        raise Unsupported("no changing loop values")
    return Binding(head, paths, tuple(sorted(carried, key=keys.get)),
                   tuple(sorted(live.keys() - changed)))
