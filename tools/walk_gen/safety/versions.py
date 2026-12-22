# SPDX-License-Identifier: Apache-2.0
"""Find producers for byte ranges, newest writes first.

Plans are candidates on one selected path. Each part needs a proved source
view on its producer snapshot and a preservation proof through every skip.
Address arithmetic here is on integers. Lean must check address equations,
bounds, separation and effects against the reached snapshots.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Span:
    root: int
    off: int
    stride: int
    size: int

    def __post_init__(self):
        if not all(type(x) is int for x in (self.root, self.off, self.stride, self.size)):
            raise ValueError("non-integer byte range")
        if self.root < 0 or not 0 <= self.size <= 2**64:
            raise ValueError("invalid root or byte count")

    def slice(self, off, size):
        if off < 0 or size < 0 or off + size > self.size:
            raise ValueError("slice exceeds byte range")
        return Span(self.root, self.off + off, self.stride, size)


def span(window):
    """Accept an active row window or a resolved memory access."""
    if isinstance(window, Span):
        return window
    if isinstance(window, dict):
        s = window["span"]
        return Span(window["root"], s["off"], s["stride"], s["size"])
    ea = getattr(window, "ea", None)
    if ea is None or ea.source != "root" or ea.width != 64:
        return None
    return Span(ea.root, ea.off, ea.stride, window.size)


@dataclass(frozen=True)
class Effect:
    at: object
    window: object
    value: object = None  # absent for scratch or a clobber without a returned value


@dataclass(frozen=True)
class Skip:
    at: object
    span: Span
    proof: object  # None requests same-root separation from the range checker


@dataclass(frozen=True)
class Part:
    off: int
    size: int
    at: object
    value: object
    src_off: int
    skips: tuple


@dataclass(frozen=True)
class Gap:
    off: int
    size: int
    at: object
    reason: str


@dataclass(frozen=True)
class Plan:
    parts: tuple
    gaps: tuple


def _apart(a, b, count):
    # Integer offsets overlap iff 1-b.size <= b.start-a.start < a.size.
    delta, step = b.off - a.off, b.stride - a.stride
    if step < 0:
        delta, step = delta + step * (count - 1), -step
    if not step:
        return delta >= a.size or delta <= -b.size
    first = max(0, (step - b.size - delta) // step)
    return first >= count or delta + step * first >= a.size


def plan(request, effects, *, count=1, exclude=None):
    """Partition a read into byte sources or explicit gaps.

    Pass effects in execution order, including only completed writes. Seed
    the history with the applicable initial view. Read all inputs to a
    call against the same history before adding its effects. A full child
    effect includes scratch. For a different root, exclude(effect, span)
    can name an external proof of separation. Booleans cannot name proofs.
    Neither alias groups nor unequal root IDs constitute proofs.
    """
    if type(count) is not int or count < 0:
        raise ValueError("invalid iteration count")
    if not count:
        return Plan((), ())
    req = span(request)
    if req is None:
        return Plan((), (Gap(0, getattr(request, "size", 0), None, "unresolved read address"),))
    pending = [(0, req, ())] if req.size else []
    parts, gaps = [], []
    for effect in reversed(tuple(effects)):
        if not pending:
            break
        write = span(effect.window)
        if write is not None and not write.size:
            continue
        work, pending = pending, []
        for off, frag, skips in work:
            if write is None:
                gaps.append(Gap(off, frag.size, effect.at, "unresolved write address"))
                continue
            if frag.root != write.root:
                proof = exclude(effect, frag) if exclude else None
                if proof is None or isinstance(proof, bool):
                    gaps.append(Gap(off, frag.size, effect.at, "possible alias across roots"))
                else:
                    pending.append((off, frag, (Skip(effect.at, frag, proof),) + skips))
                continue
            if _apart(frag, write, count):
                pending.append((off, frag, (Skip(effect.at, frag, None),) + skips))
                continue
            if count > 1 and frag.stride != write.stride:
                gaps.append(Gap(off, frag.size, effect.at, "iteration-dependent overlap"))
                continue
            lo = max(0, write.off - frag.off)
            hi = min(frag.size, write.off + write.size - frag.off)
            for pos, length in ((0, lo), (hi, frag.size - hi)):
                if length:
                    remainder = frag.slice(pos, length)
                    pending.append((off + pos, remainder,
                                    (Skip(effect.at, remainder, None),) + skips))
            if effect.value is None:
                gaps.append(Gap(off + lo, hi - lo, effect.at, "clobber without contents"))
            else:
                parts.append(Part(off + lo, hi - lo, effect.at, effect.value,
                                  frag.off + lo - write.off, skips))
    gaps.extend(Gap(off, frag.size, None, "missing entry bytes") for off, frag, _ in pending)
    return Plan(tuple(sorted(parts, key=lambda p: p.off)), tuple(sorted(gaps, key=lambda g: g.off)))
