/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Retry

/-! At the verify BL the signature address is SP+5, one byte after the
status. The entire source lies above the nested stack, and below the
saved pairs. The destination is external to the entire stack. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure VerifyArgs (c : Call) (sig : Bytes 64) (v : StateSnap) : Prop where
  sp : v.sp = c.sp
  key : v.g[0] = c.init.g[1]
  msg : v.g[1] = c.init.g[2]
  ptr : v.g[2] = c.sp + 5#64
  skBytes : SHA.Buffer v.V v.g[0] c.a.sk
  msgBytes : SHA.Buffer v.V v.g[1] c.a.msg
  sigBytes : SHA.Buffer v.V v.g[2] sig
  keySep : ∀ j, j < 32 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j)
  msgSep : ∀ j, j < 32 → beyond v.sp (v.g[1] + BitVec.ofNat 64 j)
  sigSep : ∀ j, j < 64 → beyond v.sp (v.g[2] + BitVec.ofNat 64 j)
  frame : ∀ q, c.outside q → v.V q = c.init.V q

variable {E : Env} {base : BitVec 64} {c : Call} {t : StateSnap} {b : Bytes 65}

theorem verifyPre (base : BitVec 64) (a : Start E c) (h : Stable c t)
    (buf : SHA.Buffer t.V (c.sp + 5#64) b) :
    VerifyArgs c (sig64Of65 b) (verifyArgs base t) := by
  have align : t.sp.toNat % 16 = 0 := h.sp.symm ▸ a.aligned
  obtain ⟨key,msg,sig⟩ := verifyBuffers (a := c.a) base align (h.keyBytes a) (h.msgBytes a)
    (by rw [h.sp]; exact buf : SHA.Buffer t.V (t.sp + 5#64) b)
  obtain ⟨x,y,z,_⟩ := Mask.args base t.g t.sp t.fl t.V
  have ptr : (verifyArgs base t).g[2] = c.sp + 5#64 :=
    z.trans ((Mask.payloadPtr _ _ _ _ _ align).trans (congrArg (· + 5#64) h.sp))
  have sp : (verifyArgs base t).sp = c.sp := h.sp
  refine ⟨sp,x.trans h.key,y.trans h.msg,ptr,key,msg,sig,?_,?_,?_,h.frame⟩
  · intro j hj
    rw [sp,show (verifyArgs base t).g[0] = c.init.g[1] from x.trans h.key]
    exact outsideBeyond (a.keySep j hj)
  · intro j hj
    rw [sp,show (verifyArgs base t).g[1] = c.init.g[2] from y.trans h.msg]
    exact outsideBeyond (a.msgSep j hj)
  · intro j hj
    rw [sp,ptr,BitVec.add_assoc,← BitVec.ofNat_add]
    exact localBeyond (by omega)

theorem copyAccess (a : Start E c) :
    SHA.Copy.Access E c.s₀ (c.sp + 5#64) c.dst 65 := by
  refine ⟨?_,?_,a.write,?_⟩
  · have := a.slots.bound
    rw [BitVec.toNat_add,show (5#64).toNat = 5 from rfl]
    omega
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact a.slots.normal _ (by omega)
  · intro i j _ e
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at e
    exact localByte (c := c) (j := 5+j.val) (by omega) (e.symm ▸ a.dstSep i.val i.isLt)

theorem accepted {i : Nat} (im : Image E base) (a : Start E c) (hi : i < 256)
    (site : ∀ sig v, VerifyArgs c sig v → VerifyCall E (pcAt base 113) c.s₀ c.es c.a sig v)
    (h : Stable c t) (key : c.es.secretValid c.a.sk = true)
    (buf : SHA.Buffer t.V (c.sp + 5#64) b)
    (attempt : c.es.attemptValid c.a.ctx c.a.sk c.a.msg (c.a.nonce i) b) :
    Contract E (pcAt base 108) (pcAt base 122) (atSnap c.s₀ t) (holds c.s₀ (Exit c)) := by
  have call := site _ _ (verifyPre base a h buf)
  have run := verify im (by rw [h.sp]; exact a.aligned)
    (by rw [h.sp,h.dst]; exact copyAccess a) (by rw [h.sp]; exact buf) hi key attempt call
  refine Contract.conseq (fun _ p => p) run ?_
  rintro z ⟨u,v,hu⟩
  exact ⟨u,h.finish a v,hu⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
