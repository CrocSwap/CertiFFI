# SPDX-License-Identifier: Apache-2.0
"""Record both lanes of a pair with one permission over their combined span."""
from ..emit_block import _fields_ctor
from .loop_skeleton import Unsupported
from . import word_checks
from .transfer import memory


TAGS = frozenset(("ldp", "stp", "ldpPost", "ldpPre", "stpPre", "stpPost"))


def moved(row):
    """True for the pairs of OpStepPairMoved.lean: LDP that moves an ordinary pointer after the load, and 32-bit pairs that move their pointer.

    Only for proofs by hand (loop_memory.OPEN_FRAME). STP that moves its pointer first is not among them: the claim asks
    for a multiple of 16 there, and an ordinary pointer rarely is one.
    """
    _, lane, _, _, wb = memory(row)
    return wb is not None and row.tag != "stpPre" and (lane == 4 or row.tag == "ldpPost" and memory(row)[0] != 31)


def access(row, wide=False):
    """`wide`: accept the pairs of `moved`, too."""
    t = row.tag
    rn, lane, regs, off, wb = memory(row)
    # No frame ends with a pre-indexed load, so LDP pre-index is for ordinary base registers.
    more = wide and t in TAGS and moved(row)
    if t not in TAGS or not more and (t in ("ldpPost", "stpPre") and rn != 31) or (t == "ldpPre" and rn == 31):
        raise Unsupported(f"{t} needs a supported pair base")
    if wb is not None and lane != 8 and not more:
        raise Unsupported(f"{t} needs 64-bit writeback lanes")
    if t.startswith("ld") and 31 in regs:
        raise Unsupported(f"{t} needs ordinary load destinations")
    return rn, lane, regs, off, wb


def alignment(row):
    return 16 if row.tag == "stpPre" else memory(row)[1]


def render(i, row, pre, post, scope, byte_aligned=False, far=False, wide=False):
    """Return new data binders, required facts, outgoing snapshot and one recorded step. `far`: see loop_memory.far_store. `wide`: see access."""
    rn, lane, (rt, rt2), off, wb = access(row, wide)
    tag = row.tag
    more = wide and moved(row)
    if byte_aligned and tag != "ldp":
        raise Unsupported("byte alignment requires LDP with an offset")
    wr = tag.startswith("st")
    bits, size = 8*lane, 2*lane
    g, sp, fl, view = (f"{pre}.{k}" for k in ("g", "sp", "fl", "V"))
    base = sp if rn == 31 else f"(baseOf {g} {sp} {rn})"
    post_index = tag.endswith("Post")
    offset = f"BitVec.ofInt 64 ({off})"
    if tag == "stpPre":
        offset = f"LoadStore.StpPre.offset {_fields_ctor(row)}"
    address = base if post_index else f"({base} + {offset})"
    addr_eq = f"(BitVec.add_zero {base})" if post_index else "rfl"
    data = [] if wr else [(f"lo{i}", bits), (f"hi{i}", bits)]
    word = "X" if lane == 8 else "W"
    method = {"ldp": f"Ldp{word}", "stp": f"Stp{word}Half", "stpPre": "StpPre",
              "stpPost": "StpPost", "ldpPost": "LdpPostFlags", "ldpPre": "LdpPre"}[tag]
    if more:
        method = tag[0].upper() + tag[1:] + word
    needs = [f"(span{i} : SpanAt {scope} {address} {size} {1 if byte_aligned else alignment(row)})"]
    stack = "(fun h => absurd h (by decide))"
    if rn == 31:
        stack = f"stack{i}"
        needs.append(f"({stack} : stackOK {sp} 31)")
    concrete_sp = f"({stack} rfl)"
    params = "" if tag == "ldpPost" and not more else f" (b := {address})"
    if wr:
        needs.append(f"(perm{i} : WriteNormalOK E s {address} {size})")
        recorded = f"perm{i}"
        side = f"rfl (by decide) rfl rfl {stack} perm{i}.toWriteOK" if tag == "stpPre" else (
            f"rfl (by decide) rfl {stack} perm{i}")
        side += f" (beq_iff_eq.mpr span{i}.aligned)"
        if tag != "stpPre":
            le = "IsaWitness.Release.Export.KitStp.stpLE" if lane == 8 else "IsaWitness.Release.Export.KitStp.stpLEW"
            store = "IsaWitness.Forms.Impl.LdstKit.storeData"
            pair = (f"(fun j => ({le} ({store} {bits} {rt} (IsaWitness.Release.Export.KitL1.onGpr {g})) "
                    f"({store} {bits} {rt2} (IsaWitness.Release.Export.KitL1.onGpr {g}))).extractLsb' (8 * j) 8)")
            if far:
                span, post, addr_eq = address, f"⟨{g}, {sp}, {fl}, patch {view} B {size} {pair}⟩", "hB"
                side = f"rfl (by decide) hB {stack} perm{i} (beq_iff_eq.mpr span{i}.aligned)"
                params = " (b := B)"
            view = f"patch {view} {address} {size} {pair}"
    else:
        params += f" (lo := lo{i}) (hi := hi{i})"
        pair = "IsaWitness.Release.Export.SvebM1b.pair16" if lane == 8 else "Pair32.pair8"
        value = f"({pair} lo{i} hi{i})"
        needs.append(f"(perm{i} : ReadOK s {view} {address} {size} {value})")
        recorded = f"⟨rfl,{value},perm{i}⟩"
        side = (f"rfl (by decide) (by decide) rfl {stack} perm{i}" if more else
                f"rfl (by decide) (by decide) rfl (by decide) (by decide) {concrete_sp} perm{i}"
                if tag == "ldpPost" else f"rfl (by decide) (by decide) (by decide) (by decide) rfl {stack} perm{i}"
                if tag == "ldpPre" else f"rfl (by decide) (by decide) (by decide) rfl {stack} perm{i}")
        for r, name in ((rt, f"lo{i}"), (rt2, f"hi{i}")):
            val = name if lane == 8 else f"(Sail.BitVec.zeroExtend {name} 64)"
            g = f"({g}.setIfInBounds {r} {val})"
    if post_index or tag == "ldpPre":
        # Pre-index writes back the address of the access itself.
        updated = f"({base} + BitVec.ofInt 64 ({wb}))"
        if rn == 31:
            sp = updated
        else:
            g = f"({g}.setIfInBounds {rn} {updated})"
    if tag == "stpPre":
        result = f"ByteAccess.savePair {pre} {_fields_ctor(row)} {address}"
        call = f"ByteAccess.savePairTimed good det (s := s) (a := {pre})"
    else:
        result = f"⟨{g}, {sp}, {fl}, {view}⟩"
        call = (f"step{method}Timed good det (s₀ := s) (g := {pre}.g) "
                f"(sp := {pre}.sp) (fl := {pre}.fl) (V := {pre}.V)")
    if far:
        address = "B"
    proof = f"""  have mem{i}Timed := {call}{params}
    {_fields_ctor(row)} (l.code {i} (by decide)) (l.code {i+1} (by decide))
    {word_checks.both(i)}
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl {side}
  have mem{i} := ByteAccess.recordAt (scope := {scope}) (s := s)
    (a := {pre}) (z := {post}) (rn := {rn}) (ix := none) (wr := {str(wr).lower()})
    (size := {size}) (off := {offset}) (b := {address})
    (l.planAt {i} (by decide)) det (l.code {i} (by decide))
    {word_checks.both(i)} rfl
    {addr_eq} {stack} (by decide) span{i} {recorded} mem{i}Timed"""
    if far:
        proof = word_checks.any_address(i, proof, address=span, size=size, alignment=lane, scope=scope, pre=pre, post=post)
    return data, needs, result, proof
