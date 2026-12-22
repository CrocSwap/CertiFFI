# SPDX-License-Identifier: Apache-2.0
"""Propose live entry values along one decoded path.

Offsets are signed bytes from entry SP, even across split allocation. A Plan
describes obligations, never evidence. Each preserve requires equality on the
actual bytes across all effects, including writes through distinct pointers.
Loop back edges and path merges require separate induction and join proofs.
"""
from dataclasses import dataclass
from typing import Optional

from .transfer import writes


@dataclass(frozen=True)
class Binding:
    src: int
    reg: Optional[int] = None
    off: Optional[int] = None

    def __post_init__(self):
        if (self.off is None) == (self.reg is None):
            raise ValueError("expected one location")
        if not 0 <= self.src < 31 or self.reg is not None and not 0 <= self.reg < 31:
            raise ValueError("expected X register")

    def lean(self):
        place = f".reg {self.reg}" if self.reg is not None else f".slot ({self.off})"
        return f"⟨{self.src},{place}⟩"


@dataclass(frozen=True)
class Need:
    word: int
    kind: str
    src: Optional[int]
    off: Optional[int]
    size: int
    reason: str
    reg: Optional[int] = None

    def window(self):
        if self.off is None:
            raise ValueError("no slot")
        return {"root": 0, "span": {"off": self.off, "stride": 0, "size": self.size}}


@dataclass(frozen=True)
class Plan:
    before: tuple
    after: tuple
    needs: tuple
    gaps: tuple
    inferred: frozenset
    deltas: tuple
    call_words: frozenset


def _root(expr):
    if expr is not None and expr.width == 64 and expr.source == "root" and expr.stride == 0:
        return expr.root, expr.off
    return None, None


def _sp(state):
    root, off = _root(state.sp)
    return off if root == 0 else None


def _bindings(regs, slots):
    return tuple(Binding(src, reg=r) for r, src in sorted(regs.items())) + tuple(
        Binding(src, off=p) for p, src in sorted(slots.items()))


def analyze(rows, trace, *, calls, frame, keeps):
    """Collect save, carry and reload witnesses. BL always replaces X30.

    'inferred' intersects return candidates on the supplied path. An empty
    gap list still requires checking every Need against the reached snapshots.
    """
    if len(rows) != len(trace) or frame < 0:
        raise ValueError("invalid trace or frame")
    wanted = frozenset(keeps) | {30}
    if not wanted <= set(range(31)):
        raise ValueError("SP is checked separately")
    regs = {r: r for r in range(31)}
    slots, killed = {}, {}
    before, after, needs, gaps, exits = [], [], [], [], []
    for i, (row, step) in enumerate(zip(rows, trace)):
        start, end = _sp(step.before), _sp(step.after)
        before.append(_bindings(regs, slots))
        if start is None or end is None:
            gaps.append(Need(i, "stack", None, None, 0, "unresolved SP"))
            break
        if (i == 0 and start != 0) or min(start, end) < -frame or max(start, end) > 0:
            gaps.append(Need(i, "stack", None, min(start, end), 0, "SP outside frame"))
        if start != end:
            needs.append(Need(i, "adjust", None, end, 0, "post-state SP"))
        child = row.tag == "bl"
        preserve = frozenset(calls.get(i, ()))
        if child:
            if i not in calls or 31 not in preserve or start != end or start % 16:
                gaps.append(Need(i, "child", None, start, 0, "missing SP preservation or alignment"))
            for r in sorted(preserve & regs.keys() - {30}):
                needs.append(Need(i, "keep", regs[r], None, 0, "child register equality", r))
        pre = regs.copy()
        for r in writes(row, preserved=preserve):
            regs.pop(r, None)
            if not child and r < 31:
                root, off = _root(step.after.regs[r])
                if off == 0 and 1 <= root <= 31:
                    regs[r] = root - 1
                    needs.append(Need(i, "bind", root-1, None, 0, "register provenance", r))
        access = step.access
        root, pos = _root(access.ea) if access else (None, None)
        if child or access and access.write:
            for p, src in tuple(slots.items()):
                if not child and root == 0 and p < pos + access.size and pos < p + 8:
                    killed[src] = Need(i, "overlap", src, p, 8, "live save overwritten")
                    del slots[p]
                else:
                    needs.append(Need(i, "preserve", src, p, 8, "child effects" if child else "store"))
        if access and root == 0 and access.lane_size == 8:
            for lane, r in enumerate(access.regs):
                p = pos + lane * 8
                if r == 31 or p < min(start, end) or p + 8 > 0:
                    continue
                if access.write and r in pre:
                    slots[p] = pre[r]
                    needs.append(Need(i, "save", pre[r], p, 8, "pre-state register", r))
                elif not access.write and p in slots:
                    regs[r] = slots[p]
                    needs.append(Need(i, "reload", slots[p], p, 8, "pre-state slot", r))
        # A popped word cannot justify a later reload after reallocation.
        slots = {p: src for p, src in slots.items() if end <= p}
        if row.tag == "ret":
            if start != 0 or row.fields != (30,):
                gaps.append(Need(i, "return", 30, start, 0, "expected entry SP and RET X30"))
            found = frozenset(r for r, src in regs.items() if r == src)
            exits.append(found)
            for r in sorted(wanted - found):
                gaps.append(killed.get(r, Need(i, "return", r, None, 0, "entry value missing", r)))
            for r in sorted(wanted & found):
                needs.append(Need(i, "return", r, None, 0, "entry register restored", r))
        after.append(_bindings(regs, slots))
    if not exits:
        gaps.append(Need(len(after), "return", None, None, 0, "no reached return candidate"))
    inferred = frozenset.intersection(*exits) if exits else frozenset()
    deltas = tuple((_sp(step.before), _sp(step.after)) for step in trace)
    return Plan(tuple(before), tuple(after), tuple(needs), tuple(gaps), inferred,
                deltas, frozenset(i for i, row in enumerate(rows) if row.tag == "bl"))


@dataclass(frozen=True)
class Projection:
    term: Optional[str]
    gaps: tuple


_NS = "CertiFFI.Card.Entry.CallSafety.Saved"


def _list(bindings):
    return "[" + ",".join(b.lean() for b in bindings) + "]"


def predicate(plan, word, entry, snap, *, after=False):
    if not 0 <= word < len(plan.after):
        raise ValueError("no saved state at this word")
    delta = plan.deltas[word][int(after)]
    bindings = plan.after[word] if after else plan.before[word]
    return f"{_NS}.Live ({entry}) ({snap}) ({delta}) {_list(bindings)}"


def establish(plan, word, *, sp, reg, slot):
    """Build a live map from machine register equalities and actual views."""
    if not 0 <= word < len(plan.after):
        raise ValueError("missing instruction state")
    if not sp:
        return Projection(None, (Need(word, "stack", None, None, 0, "missing SP equation"),))
    gaps = []
    term = f"{_NS}.Live.empty ({sp})"
    for b in reversed(plan.before[word]):
        if b.reg is not None:
            eq = reg(b.src, b.reg)
            kind, operands = "register", f"{b.src} {b.reg}"
        else:
            eq = slot(b.src, b.off)
            kind, operands = "spilled", f"{b.src} ({b.off})"
        if not eq:
            gaps.append(Need(word, kind, b.src, b.off, 8, "no reached equation", b.reg))
        elif not gaps:
            term = f"{_NS}.Live.{kind} ({term}) {operands} ({eq})"
    return Projection(None if gaps else term, tuple(gaps))


def project(plan, word, *, live, child, pc, mask, writes, frame, exclude=None, count=1):
    """Keep an entry value only via a proved child effect or register result."""
    if word not in plan.call_words or word >= len(plan.after):
        raise ValueError("expected a call on the selected path")
    mask = frozenset(mask)
    if 31 not in mask or not mask <= set(range(32)):
        return Projection(None, (Need(word, "child", None, None, 0, "invalid SP or keep mask"),))
    regs = sorted(mask - {30, 31})
    post = plan.after[word]
    writes = tuple(writes)
    gaps = [n for n in plan.gaps if n.word == word]
    mem = f"{_NS}.Preserved.nil"
    for b in reversed(post):
        if b.reg is not None:
            if b.reg not in regs:
                gaps.append(Need(word,"keep",b.src,None,0,"child clobber",b.reg))
            continue
        if not writes:
            mem = f"{_NS}.Preserved.cons (off := {b.off}) (fun _ _ => ({frame}) _) ({mem})"
            continue
        from .versions import preserve
        need = Need(word, "preserve", b.src, b.off, 8, "child effects")
        kept = preserve(need.window(), writes, frame, exclude=exclude, count=count)
        if kept.term is None or kept.gaps:
            gaps.append(Need(word,"preserve",b.src,b.off,8,str(kept.gaps)))
        else:
            mem = f"{_NS}.Preserved.cons (off := {b.off}) ({kept.term}) ({mem})"
    if gaps:
        return Projection(None, tuple(gaps))
    term = (f"{_NS}.Live.project (pc := {pc}) (mask := {regs}) "
            f"(post := {_list(post)}) ({live}) (by decide +kernel) ({child}) ({mem})")
    return Projection(term, ())
