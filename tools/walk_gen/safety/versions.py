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


_NS = "CertiFFI.Card.Entry.CallSafety.Versions"


@dataclass(frozen=True)
class Preservation:
    term: object
    gaps: tuple


def _term(text):
    if not isinstance(text, str) or not text.strip():
        raise ValueError("expected a Lean term")
    return f"({text})"


def preserve(request, writes, frame, *, exclude=None, count=1):
    """Produce a SameOn proof against a single returned frame.

    Pass all effects, including scratch, in the binder order of
    frame : ∀ a, n₁ ≤ (a-p₁).toNat → ... → U a = V a.
    No intermediate state is assumed. Supply an Apart proof term through
    exclude(effect, requested_span) for other roots or varying offsets.
    Apply the result at the expected SameOn type with addresses normalized
    to base + BitVec.ofInt 64 off for fixed offsets.
    """
    if type(count) is not int or count <= 0:
        raise ValueError("preservation requires a live iteration")
    req = span(request)
    if req is None:
        return Preservation(None, (Gap(0, getattr(request, "size", 0), None,
                                       "unresolved preserved range"),))
    if not req.size:
        return Preservation("(fun j hj => False.elim (Nat.not_lt_zero j hj))", ())
    proofs, gaps = [], []
    for effect in writes:
        w = span(effect.window)
        reason = None
        if w is None:
            reason = "unresolved write address"
        elif not w.size:
            proofs.append(None)
        elif w.root == req.root and not w.stride and not req.stride:
            distance = (req.off - w.off) % 2**64
            if distance < w.size or distance + req.size > 2**64:
                reason = "overlapping write"
            else:
                proofs.append(f"({_NS}.Apart.offset ({w.off}) {w.size} "
                              f"({req.off}) {req.size} (by decide))")
        else:
            proof = exclude(effect, req) if exclude else None
            if isinstance(proof, str) and proof.strip():
                proofs.append(_term(proof))
            else:
                reason = "missing separation for distinct roots or affine offsets"
        if reason:
            gaps.append(Gap(0, req.size, effect.at, reason))
    if gaps:
        return Preservation(None, tuple(gaps))
    binder = "byteIndex"
    while binder in frame or any(term and binder in term for term in proofs):
        binder += "_"
    args = [f"({p} {binder} h{binder})" if p else "(Nat.zero_le _)" for p in proofs]
    body = " ".join([_term(frame), "_", *args])
    return Preservation(f"(fun {binder} h{binder} => {body})", ())


@dataclass(frozen=True)
class Store:
    view: str
    frame: str
    addr: str


def store(before, addr, size, data):
    """Proofs for one Walk.patch storing a little-endian word."""
    if type(size) is not int or not 0 < size <= 2**64:
        raise ValueError("invalid store size")
    args = f"{_term(before)} {_term(addr)} {size} {_term(data)}"
    return Store(f"({_NS}.wordView.ofPatch {args} (by decide))",
                 f"({_NS}.Effect.ofWord {args})", addr)


def read(view, normal, low):
    """Construct ReadOK from wordView, NormalLeaf on each byte and low."""
    return f"({_NS}.wordView.readOK {_term(view)} {_term(normal)} {_term(low)})"


def slot(off, writes, *, reg, exclude=None, count=1):
    """Reconstruct an 8-byte saved entry value after a straight-line block.

    Each write is Effect(word, access, (store(...), normalized_address_proof)).
    Use unique word IDs, and pass all stores up to the use. The address
    proof has the original effective address on the left. reg(word, lane)
    identifies the pre-store lane data with the requested entry register.
    A child post with multiple effects requires preserve on its whole frame.
    """
    req = Span(0, off, 0, 8)
    history = tuple(writes)
    by_word = {effect.at: effect for effect in history}
    if len(by_word) != len(history):
        raise ValueError("slot requires unique store identifiers")
    if not count:
        raise ValueError("slot requires a live iteration")
    candidate = plan(req, history, count=count, exclude=exclude)
    if candidate.gaps:
        return Preservation(None, candidate.gaps)

    def missing(word, reason):
        return Preservation(None, (Gap(0, 8, word, reason),))

    if len(candidate.parts) != 1:
        return missing(None, "slot split across stores")
    piece = candidate.parts[0]
    source = by_word[piece.at]
    w = span(source.window)
    if (w.stride or w.size not in (8, 16) or piece.src_off % 8 or
            getattr(source.window, "lane_size", 8) != 8):
        return missing(piece.at, "unsupported saved lane")
    lane = piece.src_off // 8
    eq = reg(piece.at, lane)
    if not eq:
        return missing(piece.at, "missing pre-store register equation")
    if w.size == 8:
        get = "BitVec.extractLsb'_eq_self"
    else:
        side = "lo" if lane == 0 else "hi"
        get = f"CertiFFI.Card.Rules.Release.Export.KitStp.stpLE_{side} _ _"
    proof, addr = piece.value
    term = (f"({_NS}.wordView.atOffset {_term(proof.view)} {_term(addr)} "
            f"{piece.src_off} 8 (by decide) (Eq.trans ({get}) {_term(eq)}))")
    for skip in piece.skips:
        e = by_word[skip.at]
        if e.value is None:
            return missing(skip.at, "missing store frame")
        f, normalized = e.value
        other = span(e.window)
        if skip.proof is not None:
            apart = _term(skip.proof)
        elif other.stride:
            return missing(skip.at, "missing affine separation")
        else:
            distance = (off - other.off) % 2**64
            if distance < other.size or distance + 8 > 2**64:
                return missing(skip.at, "modular overlap")
            apart = f"({_NS}.Apart.offset ({other.off}) {other.size} ({off}) 8 (by decide))"
        frame = f"({_NS}.Effect.atAddr {_term(f.frame)} {_term(normalized)})"
        same = f"({_NS}.Effect.keep {frame} {apart})"
        term = f"({_NS}.wordView.carry {term} {same})"
    return Preservation(term, ())


@dataclass(frozen=True)
class Source:
    """A live typed pair buffer, or bytes plus a read grant.

    same may be a SameOn proof for the entire window, or a callback
    (off, n) naming a proof just for that subrange. The latter permits
    intervening writes elsewhere in the window.
    """
    size: int
    present: object = None
    grant: object = None
    word: object = None
    pair: object = None
    same: object = None

    def __post_init__(self):
        if type(self.size) is not int or not 0 <= self.size <= 2**64:
            raise ValueError("invalid byte count")
        if sum(v is not None for v in (self.present, self.word, self.pair)) != 1:
            raise ValueError("expected exactly one byte source")
        if self.pair is None:
            _term(self.grant)


def reader(sources):
    """Return read(window_index, off, n) -> Lean ReadOK term.

    Select the grant independently from the byte version. Passing a
    typed pair buffer uses its pair method at the actual load offset.
    The caller supplies live sources in the decoded access order.
    """
    def project(j, off, n):
        src = sources[j]
        if type(off) is not int or type(n) is not int or off < 0 or n <= 0 or off + n > src.size:
            raise ValueError("read exceeds source")
        args = f"{off} {n} (by decide)"
        if src.pair is not None:
            if n != 16:
                raise ValueError("expected 16-byte pair")
            proof = f"({_term(src.pair)}.pair {off} (by decide))"
        else:
            if src.word is not None:
                view = f"({_NS}.wordView.lane {_term(src.word)} {args})"
            else:
                part = f"({_NS}.Present.slice {_term(src.present)} {args})"
                view = f"({_NS}.Present.word {part})"
            proof = f"(({_term(src.grant)}.sub {args}).readOK {view})"
        if src.same is None:
            return proof
        if callable(src.same):
            same = _term(src.same(off, n))
        else:
            same = f"({_NS}.SameOn.slice {_term(src.same)} {args})"
        return f"({_NS}.SameOn.readOK {same} {proof})"

    return project


@dataclass(frozen=True)
class PairBlock:
    bindings: str
    words: frozenset
    proofs: dict

    def read(self, i, view, addr, size, data):
        """Use the exact view and witnesses required by the block field."""
        if i not in self.words or str(size) != "16":
            raise ValueError(f"no paired read for word {i}")
        return f"({_NS}.readAt {self.proofs[i]} addr{i})"


def _carry_stores(term, roots, request, stores, exclude):
    """Apply each completed patch to a proof on the block's input view."""
    from .blocks import _relative

    src = roots[request.root]
    for effect in stores:
        w = span(effect.window)
        if w is None or effect.value is None:
            raise ValueError(f"unresolved patch at word {effect.at}")
        proof, eq = effect.value
        dst, pos, normalized = _relative(roots, effect.window.ea, w.size, eq, _term(proof.addr))
        if w.root == request.root:
            if pos < request.off + request.size and request.off < pos + w.size:
                raise ValueError(f"load needs refreshed bytes from word {effect.at}")
            apart = (f"({_NS}.Apart.offset {pos} {w.size} "
                     f"{request.off} {request.size} (by decide))")
        elif w.root == 0 or request.root == 0:
            group = src if w.root == 0 else dst
            sep = _term(group["apart"])
            if request.root == 0:
                sep = f"(Or.symm {sep})"
            apart = (f"({_NS}.Apart.subranges {_term(dst['span'])}.low "
                     f"{_term(src['span'])}.low {sep} {pos} {w.size} "
                     f"{request.off} {request.size} (by decide) (by decide))")
        else:
            external = exclude(effect, request) if exclude else None
            if not external:
                raise ValueError(f"possible alias through word {effect.at}")
            apart = _term(external)
        frame = f"({_NS}.Effect.atAddr {_term(proof.frame)} ({normalized}))"
        same = f"({_NS}.Effect.keep {frame} {apart})"
        term = f"({_NS}.SameOn.readOK {same} {term})"
    return term

def block_pairs(steps, roots, sources, start, end, *, stores=None, exclude=None):
    """Emit fixed-offset 64-bit pair witnesses for [start, end).

    Source allocation bases must match the block address projections.
    A callable sources(i, root) may select the version before word i.
    With stores from saved.block_stores, supply block-entry sources. Apply
    all preceding effects using the allocation facts and any additional
    exclude(effect, allocation_relative_request) proof. Without stores,
    supply the actual intermediate view, including any needed SameOn.
    """
    if not 0 <= start <= end <= len(steps):
        raise ValueError("invalid block range")
    if stores is not None:
        stores = tuple(stores)
        required = [(i, steps[i].access) for i in range(start, end)
                    if steps[i].access is not None and steps[i].access.write]
        if [(e.at, e.window) for e in stores] != required:
            raise ValueError("incomplete or unordered store history")
    proofs, bindings = {}, []
    for i in range(start, end):
        access = steps[i].access
        if access is None or access.write:
            continue
        req = span(access)
        if req is None or req.stride or req.root not in roots:
            raise ValueError(f"unresolved load origin at word {i}")
        if access.size != 16 or access.lane_size != 8:
            raise ValueError(f"expected two 64-bit lanes at word {i}")
        size = roots[req.root]["size"]
        src = sources(i, req.root) if callable(sources) else sources[req.root]
        if size != src.size:
            raise ValueError(f"source extent mismatch at word {i}")
        off = req.off + (size if req.root == 0 else 0)
        term = reader({req.root: src})(req.root, off, access.size)
        # Block definitions take all load witnesses, even future ones.
        # Bind the data first, then transport the same data at BlockOk.
        proofs[i] = f"({_NS}.asPair load_{i})"
        if stores:
            prior = (e for e in stores if e.at < i)
            part = Span(req.root, off, 0, req.size)
            proofs[i] = _carry_stores(proofs[i], roots, part, prior, exclude)
        bindings.extend([f"  have load_{i} := {term}",
                         f"  let lo_{i} := {_NS}.pairLo load_{i}",
                         f"  let hi_{i} := {_NS}.pairHi load_{i}"])
    return PairBlock("".join(line + "\n" for line in bindings), frozenset(proofs), proofs)
