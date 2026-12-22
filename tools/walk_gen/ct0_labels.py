# SPDX-License-Identifier: Apache-2.0
"""CT0 extensions of the shared function description.

A label selects secret bytes, never a proof that other bytes are public.
Overlapping windows contribute by union. At a call, compare the resulting
physical byte sets under the actual translations, not the names of slots.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass

from .function_spec import Buffer, FunctionSpec


@dataclass(frozen=True)
class Label:
    """True marks secret contents, independently of the public pointer."""
    entry: bool
    exit: bool

    def __post_init__(self):
        if type(self.entry) is not bool or type(self.exit) is not bool:
            raise ValueError("expected explicit entry and exit secrecy bits")


@dataclass(frozen=True)
class Labels:
    """Indexed by the core's buffer order, with no copy of ABI or scope data."""
    spec: FunctionSpec
    buffers: tuple[Label, ...]
    public_suffix: int = 0

    def __post_init__(self):
        if len(self.buffers) != len(self.spec.buffers) or not all(
                isinstance(label, Label) for label in self.buffers):
            raise ValueError("each buffer requires one label")
        if type(self.public_suffix) is not int or not 0 <= self.public_suffix <= self.spec.frame:
            raise ValueError("public saves must fit the function's own frame")

    @classmethod
    def bind(cls, spec: FunctionSpec, labels: Mapping[tuple[str, str], Label],
             *, public_suffix: int = 0) -> Labels:
        """Select one symbol from a shared extension. Never default to public."""
        expected = tuple((spec.symbol, b.name) for b in spec.buffers)
        actual = {key for key in labels if key[0] == spec.symbol}
        if set(expected) != actual:
            raise ValueError(f"missing or unknown labels for {spec.symbol}: {set(expected) ^ actual}")
        return cls(spec, tuple(labels[key] for key in expected), public_suffix)

    def render(self, phase: str, *, depth: int, sp: str,
               base: Callable[[Buffer], str],
               term: Callable[[str], str] = str) -> str:
        """Emit a Lean VA predicate using entry-time bindings and total depth.

        'writes' is the private destination allowance, not write permission.
        The caller must still prove StoresIn, physical secrecy and separation
        from public saves. Public stores require a distinct agreement proof.
        """
        if phase not in ("entry", "exit", "writes"):
            raise ValueError("unknown CT0 phase")
        if type(depth) is not int or depth < self.spec.frame or depth % 16:
            raise ValueError("invalid total stack depth")
        windows = []
        for b, label in zip(self.spec.buffers, self.buffers, strict=True):
            if not (label.entry if phase == "entry" else label.exit):
                continue
            if phase == "writes" and not b.writable:
                continue
            if b.size == 0 or b.active == "False":
                continue
            size = str(b.size) if isinstance(b.size, int) else term(b.size)
            guard = None if b.active == "True" else term(b.active)
            windows.append((base(b), f"({size} : Nat)", guard))
        private = depth - self.public_suffix
        if private:
            windows.append((f"({sp}) - {depth}#64", str(private), None))

        # Avoid capturing names from entry-time Lean expressions.
        def fresh(name: str) -> str:
            while any(name in expr for w in windows for expr in w if expr):
                name += "'"
            return name

        addr, off = fresh("q"), fresh("i")
        parts = []
        for start, length, guard in windows:
            span = (f"(∃ {off} < {length}, {addr} = ({start}) + "
                    f"BitVec.ofNat 64 {off})")
            parts.append(span if guard is None else f"(({guard}) ∧ {span})")
        return f"fun ({addr} : BitVec 64) => " + (" ∨ ".join(parts) or "False")
