# SPDX-License-Identifier: Apache-2.0
"""Per-access affine windows for a scalar loop, relative to entry registers.

These are candidate expressions, not grants. The emitter must prove the
effective address from the reached registers, link any chosen count register
to the trip count, and supply the current bytes separately for each read.
"""

from dataclasses import dataclass

from .loop_paths import paths as enumerate_paths
from .loop_skeleton import Unsupported, _add, _walk, discover
from .transfer import memory


@dataclass(frozen=True)
class Window:
    word: int
    base: int
    index: int | None
    size: int
    align: int
    write: bool
    terms: tuple[tuple[int, int], ...]
    offset: int
    stride: int
    count_scale: int
    paths: tuple[int, ...]

    def start(self, count, i):
        """Signed entry-relative byte displacement before machine wrapping."""
        if not 0 <= i < count:
            raise ValueError("no visit at this index")
        return self.offset + self.count_scale * count + self.stride * i

    def slice(self, count):
        """Render a Lean Range.Slice, preserving negative offsets and strides."""
        off = str(self.offset)
        if self.count_scale:
            off += f" + ({self.count_scale}) * (↑({count} : Nat) : Int)"
        return f"(⟨{off}, {self.stride}, {self.size}⟩ : Range.Slice)"

    def root(self, gpr, sp):
        """Render the entry contribution. Register 31 as base denotes SP."""
        terms = []
        for r, k in self.terms:
            name = f"({sp})" if r == 31 else f"({gpr})[{r}]"
            terms.append(name if k == 1 else f"({name} * BitVec.ofInt 64 ({k}))")
        return "(" + " + ".join(terms or ["0#64"]) + ")"


def windows(rows, skeleton, *, count_reg=None, paths=None):
    """Return windows keyed by listing word, not execution order.

    Walk the selected path in order and look up each visited word. A rotated
    loop may visit a store before a lower-numbered load.

    By default Window.paths indexes skeleton.paths (back edges only).
    Pass the composed paths to index the complete program, including
    early and normal exits. Only cyclic memory sites have loop windows.

    Keep separate sites even when their offsets coincide. No sorting of
    accesses by address: a path can read a byte written by an earlier step.
    A register representing the *initial* count can be factored out to
    express descending offsets, e.g. n - 1 - i. Never infer it from the
    latch register, which may hold a pointer or an updated value.
    """
    if count_reg is not None and not 0 <= count_reg < 31:
        raise Unsupported("expected an entry count register")
    entry = skeleton.setup[0] if skeleton.setup else skeleton.head
    if skeleton != discover(rows, entry):
        raise Unsupported("stale skeleton")
    visits = skeleton.paths
    if paths is not None:
        if paths != enumerate_paths(rows, skeleton, entry):
            raise Unsupported("stale program paths")
        visits = tuple(p.words for p in paths)
    initial, _ = _walk(rows, skeleton.setup)
    result = {}
    for c in skeleton.cursors:
        origin = c.displacement, ()
        for r, coeff in c.terms:
            origin = _add(origin, initial[r], coeff)
        if origin is None:
            raise Unsupported(f"unknown entry address at {c.word}")
        off, terms = origin
        scale = dict(terms).get(count_reg, 0)
        root = tuple((r, k) for r, k in terms if r != count_reg)
        _, align, lanes, _, _ = memory(rows[c.word])
        if align * len(lanes) != c.size:
            raise Unsupported(f"inconsistent access size at {c.word}")
        indices = tuple(j for j, path in enumerate(visits) if c.word in path)
        result[c.word] = Window(c.word, c.base, c.index, c.size, align, c.write,
                                root, off, c.stride, scale, indices)
    return result
