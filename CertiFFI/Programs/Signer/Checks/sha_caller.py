# SPDX-License-Identifier: Apache-2.0
"""Local invariant bindings for the recorded SHA caller."""
from walk_gen.record_caller import Caller, tracked
from sha_descriptions import args

FACTS = """
open CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
variable {m : ByteArray}

theorem World.len (msg : Full.Message s₀ init m) : ctx.args.x3.toNat = m.size := by
  have eq := ctx.ready.scalar3
  rw [ctx.snap.2.1] at eq
  rw [← eq]; exact msg.count

theorem World.arg (msg : Full.Message s₀ init m) (hp : 0 < m.size) : init.g[2] = ctx.args.p2 := by
  have eq := ctx.ready.reg2 (by rw [ctx.len msg]; exact hp)
  rwa [ctx.snap.2.1] at eq

include ctx in
theorem World.message (msg : Full.Message s₀ init m) (hp : 0 < m.size) :
    SpanAt P init.g[2] m.size 1 := by
  have grant := ctx.ready.span2 (by rw [ctx.len msg]; exact hp)
  rwa [ctx.len msg, ← ctx.arg msg hp] at grant

include ctx in
theorem World.table {ptr : BitVec 64} {keys : View} (eng : Engine E s₀ base init ptr keys) :
    ptr = (Load.layout.rodataBase + BitVec.ofNat 64 Load.layout.sha256KOff) + BitVec.ofNat 64 0 := by
  rw [← eng.relocated Sha.initial init, Compression.relocated, ctx.linkedBase,
    show Compression.tableAddress (Shared.base Gen.CtHmacSha256.listing) = _ from
      Shared.shaTableAt _ (by decide +kernel)]
  exact (BitVec.add_zero _).symm
"""


def caller_sources(root, roots, incoming):
    if not incoming or not {"ct_hmac_sha256", "ct_sha256_compress"} <= set(roots):
        return {}
    files = ("Enter Prepared Subcall Flow Padding ThroughInner OuterMask OuterCall "
             "OuterCopy FinalCall HmacContract").split()
    edges = tracked(root, ("SHA.Edges", "SHA.HmacCopy", "SHA.MaskRegion"))
    proofs = tracked(root, ("SHA." + x for x in files))
    prop = "Compression.RegionWindows E P (sub s₀ t (pcAt base i) s b ptr keys)"
    fixed = args("pre.dstPtr", "(by rw [pre.srcPtr]; simp only [Padding.addr, stack, ctx.sp]; bv_omega)")
    calls = {45: args("pre.statePtr", "(by rw [pre.blockPtr,stack,ctx.sp]; bv_omega)"),
             120: fixed,
             157: args("pre.dstPtr", "(by rw [pre.srcPtr,stack,ctx.sp]; bv_omega)"), 183: fixed}
    return {"ct_hmac_sha256": Caller("SHA.Hmac", "ct_sha256_compress", edges, proofs,
                                    ("SHA.Table",), FACTS, "compress", prop, calls, (81,), "h.sp", "pre.sp")}
