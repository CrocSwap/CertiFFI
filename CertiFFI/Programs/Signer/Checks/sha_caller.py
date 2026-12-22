# SPDX-License-Identifier: Apache-2.0
"""Local invariant bindings for the recorded SHA caller."""
from walk_gen.record_caller import Caller, tracked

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
    ptr = (layout.rodataBase + BitVec.ofNat 64 layout.sha256KOff) + BitVec.ofNat 64 0 := by
  rw [← eng.relocated Sha.initial init, Compression.relocated, ctx.linkedBase]
  decide +kernel
"""


def args(dst, src):
    return f"""(by rw [pre.sp, stack, ctx.sp]; bv_omega)
        (by rw [pre.sp]; exact ctx.budget) (by rw [{dst},stack,ctx.sp]; bv_omega)
        {src} (ctx.table eng)"""


def caller_sources(root, roots, incoming):
    if not incoming or not {"ct_hmac_sha256", "ct_sha256_compress"} <= set(roots):
        return {}
    files = ("Enter Prepared Subcall Flow Padding ThroughInner OuterMask OuterCall "
             "OuterCopy FinalCall HmacContract").split()
    edges = tracked(root, ("SHA.Edges", "SHA.HmacCopy", "SHA.MaskRegion"))
    proofs = tracked(root, ("SHA." + x for x in files))
    prop = "Compression.RegionWindows E P (sub s₀ t (pcAt base i) s b ptr keys)"
    frames = {17: "h.sp", 23: "pre.sp"}
    masks = {"Mask.innerLoop": "(by rw [src']; exact ctx.span1)", "Mask.outerLoop": "(by rw [h.src]; exact ctx.span1)"}
    loops = {21: "(by rw [h.src]; exact ctx.frame.subspan 40 (by decide) rfl (by decide) (by decide))",
             11: """(by
          rw [h.src, suffix]
          have positive : 0 < m.size := by have := (bounds msg.length).1; omega
          exact (ctx.message msg positive).subspan (64*(m.size/64)) (by omega) rfl (by decide) (Nat.one_dvd _))"""}
    fixed = args("pre.dstPtr", "(by rw [pre.srcPtr]; simp only [Padding.addr, stack, ctx.sp]; bv_omega)")
    calls = {45: args("pre.statePtr", "(by rw [pre.blockPtr,stack,ctx.sp]; bv_omega)"),
             52: args("dest", "n (by rw [ctx.len msg]; omega) (by rw [toBlock,pre.stream.source,ctx.arg msg (by omega),Nat.zero_add])"),
             120: fixed,
             157: args("pre.dstPtr", "(by rw [pre.srcPtr,stack,ctx.sp]; bv_omega)"), 183: fixed}
    return {"ct_hmac_sha256": Caller("SHA.Hmac", "ct_sha256_compress", edges, proofs,
                                    ("SHA.Table",), FACTS, "compress", prop, calls, loops, masks, frames)}
