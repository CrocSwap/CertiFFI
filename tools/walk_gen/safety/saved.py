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
    rows: tuple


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
                deltas, frozenset(i for i, row in enumerate(rows) if row.tag == "bl"),
                tuple(rows))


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
                gaps.append(Need(word, "keep", b.src, None, 0, "child clobber", b.reg))
            continue
        from .versions import preserve
        need = Need(word, "preserve", b.src, b.off, 8, "child effects")
        kept = preserve(need.window(), writes, frame, exclude=exclude, count=count)
        if kept.term is None or kept.gaps:
            gaps.append(Need(word, "preserve", b.src, b.off, 8, str(kept.gaps)))
        else:
            mem = f"{_NS}.Preserved.cons (off := {b.off}) ({kept.term}) ({mem})"
    if gaps:
        return Projection(None, tuple(gaps))
    term = (f"{_NS}.Live.project (pc := {pc}) (mask := {regs}) "
            f"(post := {_list(post)}) ({live}) (by decide +kernel) ({child}) ({mem})")
    return Projection(term, ())


def establish_block(plan, word, *, sp, reg, writes, gpr, entry="a", snap="t",
                    exclude=None, count=1):
    """Establish live values from the first block's reached snapshots.

    writes contains versions.Effect(i, access, (versions.store(...), hVA)).
    gpr(i) names the register vector before instruction i. reg(i, src, j)
    proves that its register j equals entry register src. The callback at
    word supplies the final register equations. No earlier BL is crossed.
    """
    from .versions import slot
    if any(i < word for i in plan.call_words):
        raise ValueError("first block cannot cross a call")
    history = tuple(writes)
    indices = [e.at for e in history]
    if indices != sorted(set(indices)) or any(i < 0 or i >= word for i in indices):
        raise ValueError("expected ordered stores before the use")
    accesses = {e.at: e.window for e in history}
    if any(not access.write for access in accesses.values()):
        raise ValueError("expected store accesses")
    missing = {}
    delta = plan.deltas[word][0]
    proofs = []
    if sp and delta is not None:
        proofs.append(f"have savedSP : ({snap}).sp = {_NS}.addr ({entry}).sp ({delta}) := {sp}")

    def register(src, j):
        eq = reg(word, src, j)
        if not eq:
            return None
        name = f"savedG{j}"
        proofs.append(f"have {name} : ({snap}).g[{j}] = ({entry}).g[{src}] := {eq}")
        return name

    def view(src, off):
        def lane_eq(i, lane):
            j = accesses[i].regs[lane]
            if j == 31 or Binding(src, reg=j) not in plan.before[i]:
                return None
            eq = reg(i, src, j)
            g = gpr(i)
            if not g or not eq:
                return None
            return (f"(IsaWitness.Release.Export.Entry.CallSafety.Versions.storeReg "
                    f"({g}) {j}#5 (by decide)).trans ({eq})")

        result = slot(off, history, reg=lane_eq, exclude=exclude, count=count)
        if result.gaps:
            missing[off] = str(result.gaps)
            return None
        # Elaborate each patch projection apart from the nested live list.
        name = f"savedSlot{len(proofs)}"
        proofs.append(f"have {name} : {_NS}.Spill ({snap}).V "
                      f"({_NS}.addr ({entry}).sp ({off})) 8 ({entry}).g[{src}] := "
                      f"{result.term}")
        return name

    live = establish(plan, word, sp="savedSP" if proofs else None, reg=register, slot=view)
    if not missing:
        if live.gaps or not proofs:
            return live
        return Projection("by { " + "; ".join(proofs + ["exact " + live.term]) + " }", ())
    return Projection(None, tuple(
        Need(n.word, n.kind, n.src, n.off, n.size, missing.get(n.off, n.reason), n.reg)
        for n in live.gaps))


def block_stores(steps_info, trace, address):
    """Project each actual patch from render_blocks and its address proof."""
    from ..record_segments import _terms
    from .versions import Effect, store
    out = []
    for i, info, pre, _ in steps_info:
        access = trace[i].access
        rhs = info["V_rhs"]
        if access is None or not access.write:
            if rhs is not None:
                raise ValueError(f"unaccounted memory change at word {i}")
            continue
        if not rhs:
            raise ValueError(f"missing store at word {i}")
        op, before, addr, _, byte = _terms(rhs)
        start, end = "(fun j => ", ".extractLsb' (8 * j) 8)"
        if (op != "patch" or before != pre[-1] or not byte.startswith(start)
                or not byte.endswith(end)):
            raise ValueError(f"unsupported patch at word {i}")
        proof = address(i)
        if not proof:
            raise ValueError(f"missing store address proof at word {i}")
        data = byte[len(start):-len(end)]
        out.append(Effect(i, access, (store(before, addr, access.size, data), proof)))
    return tuple(out)


def buffer_exclusion(roots):
    """Produce an exclude(effect, slot) callback using entry projections.

    The stack projection's reg proof identifies the entry SP with the top
    of the reservation. Buffer regs are equal to the allocation bases.
    Both low bounds and stack separation are checked in Lean.
    """
    from .versions import span
    stack = roots[0]
    depth = stack["size"]

    def exclude(effect, slot):
        buf = span(effect.window)
        if (not buf or not buf.root or buf.stride or slot.root or slot.stride
                or buf.root not in roots):
            return None
        dst = roots[buf.root]
        start = depth + slot.off
        if (start < 0 or start + slot.size > depth or buf.off < 0
                or buf.off + buf.size > dst["size"]):
            return None
        if not all((stack["reg"], dst["reg"], stack["span"], dst["span"], dst["apart"])):
            return None
        return (f"{_NS}.bufferApart {depth} {dst['size']} {buf.off} {buf.size} "
                f"{start} {slot.size} ({slot.off}) ({stack['reg']}) ({dst['reg']}) "
                f"({stack['span']}).low ({dst['span']}).low ({dst['apart']}) (by decide)")

    return exclude


def resume(plan, prior, word, *, live, equations, writes=(), exclude=None,
           entry="a", snap="t"):
    """Transport a projected live map across a single ordinary block.

    The block starts with the returned or control-flow snapshot. Local equations must
    be about that snapshot. Store address proofs normalize to entry roots.
    """
    from .versions import preserve
    if (not 0 <= prior < word < len(plan.before)
            or any(prior < i < word for i in plan.call_words)
            or equations.start != prior + 1 or max(equations.states) != word):
        raise ValueError("expected one complete ordinary block")
    history = tuple(writes)
    expected = [i for i in range(prior + 1, word)
                if equations.steps[i].access and equations.steps[i].access.write]
    if [e.at for e in history] != expected:
        raise ValueError("missing or out of order block stores")
    old = plan.after[prior]
    delta = plan.deltas[word][0]
    if (delta != plan.deltas[prior][1] or equations.local(word, 31) != equations.stack):
        return Projection(None, (Need(word, "stack", None, delta, 0, "expected unchanged SP"),))
    proofs = [f"have resumeSP : ({snap}).sp = {_NS}.addr ({entry}).sp ({delta}) := "
              f"Eq.trans ({equations.local_eq(word, 31)}) ({live}).sp"]

    def reg(src, j):
        rhs = equations.local(word, j)
        for b in old:
            if b.reg is not None and b.src == src and rhs == f"{equations.g}[{b.reg}]":
                proof = f"{_NS}.Live.regEq ({live}) {src} {b.reg} (by decide +kernel)"
                proofs.append(f"have resumeG{j} : ({snap}).g[{j}] = ({entry}).g[{src}] := "
                              f"Eq.trans ({equations.local_eq(word, j)}) ({proof})")
                return f"resumeG{j}"
        return None

    def slot(src, off):
        if Binding(src, off=off) not in old:
            return None
        term = f"{_NS}.Live.slotEq ({live}) {src} ({off}) (by decide +kernel)"
        for e in history:
            proof, addr = e.value
            frame = f"CertiFFI.Card.Entry.CallSafety.Versions.Effect.atAddr ({proof.frame}) ({addr})"
            same = preserve(Need(word, "preserve", src, off, 8, "store").window(),
                            (e,), frame, exclude=exclude)
            if same.gaps:
                return None
            term = f"{_NS}.Spill.carry ({term}) ({same.term})"
        name = f"resumeSlot{len(proofs)}"
        proofs.append(f"have {name} : {_NS}.Spill ({snap}).V "
                      f"({_NS}.addr ({entry}).sp ({off})) 8 ({entry}).g[{src}] := {term}")
        return name

    out = establish(plan, word, sp="resumeSP", reg=reg, slot=slot)
    if out.gaps:
        return out
    return Projection("by { " + "; ".join(proofs + ["exact " + out.term]) + " }", ())


def resumed_address(plan, prior, word, *, live, equations, entry="a"):
    """Rebase an immediate access through a retained copy of a buffer pointer."""
    from ..record_segments import _terms
    from .transfer import memory
    if not 0 <= prior < word < len(plan.before) or equations.start != prior + 1:
        raise ValueError("expected a resumed block")
    access = equations.steps[word].access
    if access is None:
        raise ValueError("expected memory access")
    root, off = _root(access.ea)
    rn, _, _, disp, _ = memory(equations.rows[word])
    if root is None or not 1 <= root <= 31 or disp != off:
        raise ValueError("expected a fixed buffer displacement")
    label = ("hWr_" if access.write else "hRead_") + str(word)
    actual = tuple(_terms(equations.fields[word][label]))[3]
    local = equations.local(word, rn)
    for b in plan.after[prior]:
        if b.reg is not None and b.src == root - 1 and local == f"{equations.g}[{b.reg}]":
            proof = f"{_NS}.Live.regEq ({live}) {b.src} {b.reg} (by decide +kernel)"
            lhs = f"{equations.gpr(word)}[{rn}]"
            return (f"(show {actual} = ({entry}).g[{b.src}] + BitVec.ofInt 64 ({off}) from "
                    f"by {{ change {lhs} + BitVec.ofInt 64 ({off}) = _; "
                    f"exact congrArg (fun x => x + BitVec.ofInt 64 ({off})) "
                    f"(Eq.trans ({equations.local_eq(word, rn)}) ({proof})) }})")
    raise ValueError("no retained copy of buffer pointer")


def initial(plan, word, *, snapshots, steps, roots, entry="a", snap="t"):
    """Build the entry block's pre-call map from its exact symbolic snapshots."""
    from .equations import projections
    eq = projections(plan.rows, steps, snapshots)
    if eq.start != 0 or max(eq.states) != word:
        raise ValueError("expected the complete first block")
    return establish_block(plan, word, sp=eq.sp(word), reg=eq.reg, gpr=eq.gpr,
                           writes=block_stores(snapshots, steps, eq.address),
                           exclude=buffer_exclusion(roots), entry=entry, snap=snap)


def between(plan, prior, word, *, snapshots, steps, roots, live, entry="a", snap="t"):
    """Carry the returned live map to the end of an ordinary segment."""
    from .equations import projections
    eq = projections(plan.rows, steps, snapshots)

    def address(i):
        return resumed_address(plan, prior, i, live=live, equations=eq, entry=entry)

    return resume(plan, prior, word, live=live, equations=eq,
                  writes=block_stores(snapshots, steps, address),
                  exclude=buffer_exclusion(roots), entry=entry, snap=snap)


def returned(plan, word, *, live, before, after, ret, roots, effects, readonly=None):
    """Project a return from its actual pre-call and returned atSnap proofs.

    ret supplies .sp and .callee relative to the pre-call state. Its .frame
    covers two low allocations in order (destination, scratch). For a read
    with no write effects, supply the separate low-byte equality as readonly.
    Footprints are at unsigned offsets from the original allocation bases.
    Derive both low ends from the original allocation proofs.
    """
    from .versions import span
    if word not in plan.call_words or word >= len(plan.after):
        raise ValueError("expected a call on the selected path")
    effects = tuple(effects)
    if len(effects) != (0 if readonly else 2):
        raise ValueError("expected read-only equality or destination and scratch")
    stack = roots[0]
    depth = stack["size"]
    exclude = buffer_exclusion(roots)
    post = plan.after[word]
    mem = f"{_NS}.Preserved.nil"
    gaps = [n for n in plan.gaps if n.word == word]
    for b in reversed(post):
        if b.reg is not None:
            if not 19 <= b.reg < 30:
                gaps.append(Need(word, "keep", b.src, None, 0, "not callee-saved", b.reg))
            continue
        k = b.off + depth
        if not 0 <= k <= depth - 8:
            gaps.append(Need(word, "stack", b.src, b.off, 8, "slot outside stack"))
            continue
        valid = (f"{_NS}.stackLow {depth} {k} 8 ({b.off}) ({stack['reg']}) "
                 f"({stack['span']}).low (by decide)")
        slot = span(Need(word, "preserve", b.src, b.off, 8, "return").window())
        bases, bounds, away = [], [], []
        for e in effects:
            w = span(e.window)
            sep = None
            if w and not w.stride:
                if w.root:
                    sep = exclude(e, slot)
                elif w.off + w.size <= b.off or b.off + 8 <= w.off:
                    sep = (f"CertiFFI.Card.Entry.CallSafety.Versions.Apart.offset "
                           f"({w.off}) {w.size} ({b.off}) 8 (by decide)")
            end = None
            if sep and w.root:
                src = roots[w.root]
                bases.append(f"({_NS}.bufferBase {w.off} ({src['reg']}))")
                end = (f"{_NS}.bufferLow {src['size']} {w.off} {w.size} "
                       f"({src['reg']}) ({src['span']}).low (by decide)")
            elif sep and 0 <= depth + w.off <= depth - w.size:
                bases.append(f"({_NS}.stackBase {depth} {depth + w.off} ({w.off}) "
                             f"({stack['reg']}) (by decide))")
                end = (f"{_NS}.stackLow {depth} {depth + w.off} {w.size} ({w.off}) "
                       f"({stack['reg']}) ({stack['span']}).low (by decide)")
            if not end:
                gaps.append(Need(word, "preserve", b.src, b.off, 8,
                                 "missing low bound or separation"))
                break
            bounds.append(f"({end})")
            away.append(f"({sep})")
        if gaps:
            continue
        if readonly:
            same = f"{_NS}.sameRead ({before}) ({after}) ({readonly}) ({valid})"
        else:
            args = " ".join(bases + bounds + [f"({valid})"] + away)
            same = f"{_NS}.sameSlot ({before}) ({after}) ({ret}).frame {args}"
        mem = f"{_NS}.Preserved.cons (off := {b.off}) ({same}) ({mem})"
    if gaps:
        return Projection(None, tuple(gaps))
    return Projection(f"{_NS}.Live.returned (post := {_list(post)}) ({live}) "
                      f"({before}) ({after}) ({ret}).sp ({ret}).callee "
                      f"(by decide +kernel) ({mem})", ())


def return_row(plan, row, *, live, before, after, ret, roots, readonly=None,
               scratch_output=None):
    """Apply the low-byte frame of a reached, single-output call.

    For an output inside scratch, scratch_output supplies its width at the
    bottom of the scratch allocation. A read-only leaf instead supplies an
    equality at every low byte. Both modes must match the return evidence.
    """
    from .versions import Effect, Span
    word = row["word"]
    if word not in plan.call_words or word >= len(plan.after):
        raise ValueError("expected a call on the selected path")
    depth, sp = row["depth"], row["sp"]
    if not 0 <= depth or sp != plan.deltas[word][0]:
        raise ValueError("inconsistent child stack")
    writes = []
    for w in row["windows"]:
        if w["mode"] not in ("read", "write", "inoutBuffer"):
            raise ValueError("unknown access mode")
        if w["mode"] != "read":
            if w["guard"]:
                raise ValueError("expected a resolved write guard")
            writes.append(Effect(word, w))
    if scratch_output is not None:
        if not 0 <= scratch_output <= depth or writes:
            raise ValueError("invalid scratch output")
        writes.append(Effect(word, Span(0, sp - depth, 0, scratch_output)))
    if readonly:
        if writes or depth:
            raise ValueError("expected a read-only leaf without scratch")
    else:
        if len(writes) != 1:
            raise ValueError("expected one output in the return frame")
        writes.append(Effect(word, Span(0, sp - depth, 0, depth)))
    return returned(plan, word, live=live, before=before, after=after, ret=ret,
                    roots=roots, effects=writes, readonly=readonly)
