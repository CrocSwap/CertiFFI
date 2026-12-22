# SPDX-License-Identifier: Apache-2.0
"""Declarative ABI and control facts shared by the walk, CT0 and entry emitters.

Symbolic expressions name public arguments or existing Lean definitions. A
description selects obligations, never evidence. Each admission, placement,
alias, rank and preservation fact must still be proved in Lean.
"""
from __future__ import annotations

from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Buffer:
    """Zero size is inactive (no pointer premises). A global uses a named base."""
    name: str
    reg: int | None
    size: int | str
    mode: str
    align: int
    base: str = ""
    active: str = "True"
    # Concrete standalone placement, separate from the semantic base term.
    rodata_offset: str = ""
    capacity: int | None = None
    residue: int = 0

    @property
    def writable(self) -> bool:
        return self.mode in ("w", "rw")


@dataclass(frozen=True)
class Scalar:
    """Use only the low bits of the register. Domain is an admission predicate."""
    name: str
    reg: int
    bits: int
    domain: str = "True"


@dataclass(frozen=True)
class LoopScope:
    """Lean context of the existing invariant, independent of the replay log.

    The generator supplies z : Args and resolves count names to scalar
    projections. Bindings introduce local aliases in dependency order.
    A binding may reference the declared byte count via {frame}.
    Use ascending for predicates indexed by iterations already completed.
    """
    imports: tuple[str, ...] = ()
    opens: tuple[str, ...] = ()
    binders: tuple[tuple[str, str], ...] = ()
    bindings: tuple[tuple[str, str], ...] = ()
    ascending: bool = False
    instances: tuple[str, ...] = ()


@dataclass(frozen=True)
class Loop:
    """Word index of header, rank/count expression and existing predicates.

    Exits and calls come from the CFG. An exit relation can distinguish
    exhaustion from an early return by its edge and current snapshot.
    """
    head: int
    count: int | str
    invariant: str
    exit_relation: str = ""
    scope: LoopScope | None = None
    # Optional evidence for a recorded caller. A helper names a mask proof.
    # Otherwise the window belongs to the sole child or the head block.
    window: str = ""
    helper: str = ""


@dataclass(frozen=True)
class FunctionSpec:
    """frame is own allocation including saves, before adding children.

    Distinct buffers are disjoint unless listed in aliases (any overlap).
    disjoint_or_same permits equality or separation. exact requires equality. A call proves the child's alias
    conditions on actual register values. All writable outputs survive in
    post, independently of additional result registers.
    """
    symbol: str
    buffers: tuple[Buffer, ...]
    frame: int
    result: tuple[str, ...]
    scalars: tuple[Scalar, ...] = ()
    loops: tuple[Loop, ...] = ()
    aliases: tuple[tuple[str, str], ...] = ()
    exact: tuple[tuple[str, str], ...] = ()
    abi: str = "aapcs64"
    clobbers: tuple[int, ...] = tuple(range(19))
    pre: str = ""
    post: str = ""
    disjoint_or_same: tuple[tuple[str, str], ...] = ()

    def __post_init__(self):
        if self.frame < 0 or self.frame % 16 or self.abi != "aapcs64":
            raise ValueError("invalid frame or unsupported ABI")
        args = self.buffers + self.scalars
        names = {a.name for a in args}
        regs = [a.reg for a in args if a.reg is not None]
        if len(names) != len(args) or len(set(regs)) != len(regs):
            raise ValueError("ambiguous argument")
        if any(r not in range(31) for r in regs) or any(r not in range(19) for r in self.clobbers):
            raise ValueError("invalid register")
        for b in self.buffers:
            if (b.reg is None) != bool(b.base) or b.align <= 0 or b.mode not in ("r", "w", "rw"):
                raise ValueError(f"invalid buffer {b.name}")
            if isinstance(b.size, int) and b.size < 0:
                raise ValueError("negative size")
            if b.rodata_offset and (b.reg is not None or b.writable):
                raise ValueError("expected a read-only global")
            if b.capacity is not None and (isinstance(b.size, int) or b.capacity < 0):
                raise ValueError("invalid dynamic capacity")
            if b.residue not in range(16) or b.residue % b.align:
                raise ValueError("invalid standalone residue")
        if any(s.bits not in (32, 64) for s in self.scalars):
            raise ValueError("unsupported scalar width")
        buffers = {b.name for b in self.buffers}
        pairs = set()
        for a, b in self.aliases + self.exact + self.disjoint_or_same:
            key = frozenset((a, b))
            if len(key) != 2 or not key <= buffers or key in pairs:
                raise ValueError("invalid or conflicting alias")
            pairs.add(key)
        for loc in self.result:
            if loc not in buffers and not re.fullmatch(r"[wx](?:[0-9]|[12][0-9]|30)", loc):
                raise ValueError("unknown result location")
        if len({l.head for l in self.loops}) != len(self.loops):
            raise ValueError("duplicate loop header")
        if any(l.head < 0 or not l.invariant or (isinstance(l.count, int) and l.count < 0)
               for l in self.loops):
            raise ValueError("invalid loop")
