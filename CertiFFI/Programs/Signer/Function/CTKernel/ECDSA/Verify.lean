/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.MaskResult
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Callees

/-! The successful attempt branch passes the first 64 payload bytes to
the verifier. The copy after return still reads the original 65 bytes,
including the recovery id. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Image (E : Env) (base : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base
  low : ∀ j, j < Gen.CtEcdsaSignInner.count → (pcAt base j).toNat < 2^55

structure Verified (es : EcdsaSpec) (a : Inputs) (t u : StateSnap) : Prop where
  sp : u.sp = t.sp
  regs : ∀ j : Fin 31, 26 ≤ j.val → j.val < 28 → u.g[j.val] = t.g[j.val]
  frame : ∀ q, beyond t.sp q → 65 ≤ (q - t.g[19]).toNat → u.V q = t.V q
  output : ∃ b : Bytes 65, SHA.Buffer u.V t.g[19] b ∧ Finish es a u.g[0] b

def verifyArgs (base : BitVec 64) (t : StateSnap) :=
  block10_out base t.g t.sp t.fl t.V

variable {E : Env} {base : BitVec 64} {s₀ : State} {es : EcdsaSpec} {a : Inputs}
  {i : Nat} {b : Bytes 65} {t : StateSnap}

theorem verifyBuffers (base : BitVec 64) (aligned : t.sp.toNat % 16 = 0)
    (key : SHA.Buffer t.V t.g[21] a.sk) (msg : SHA.Buffer t.V t.g[20] a.msg)
    (out : SHA.Buffer t.V (t.sp + 5#64) b) :
    let v := verifyArgs base t
    SHA.Buffer v.V v.g[0] a.sk ∧ SHA.Buffer v.V v.g[1] a.msg ∧
      SHA.Buffer v.V v.g[2] (sig64Of65 b) := by
  obtain ⟨h0,h1,h2,_⟩ := Mask.args base t.g t.sp t.fl t.V
  dsimp only [verifyArgs]
  rw [h0,h1,h2,Mask.payloadPtr _ _ _ _ _ aligned]
  exact ⟨key,msg,signature out⟩

private theorem inFrame (sp : BitVec 64) (j : Fin 65) :
    beyond sp (sp + 5#64 + BitVec.ofNat 64 j.val) := by
  unfold beyond
  rw [show sp + 5#64 + BitVec.ofNat 64 j.val - (sp - 3808#64) =
    BitVec.ofNat 64 j.val + 3813#64 by bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat, show (3813#64).toNat = 3813 from rfl]
  omega

theorem verify (im : Image E base) (aligned : t.sp.toNat % 16 = 0)
    (access : SHA.Copy.Access E s₀ (t.sp + 5#64) t.g[19] 65)
    (out : SHA.Buffer t.V (t.sp + 5#64) b) (hi : i < 256)
    (key : es.secretValid a.sk = true)
    (attempt : es.attemptValid a.ctx a.sk a.msg (a.nonce i) b)
    (call : VerifyCall E (pcAt base 113) s₀ es a (sig64Of65 b) (verifyArgs base t)) :
    Contract E (pcAt base 108) (pcAt base 122) (atSnap s₀ t)
      (holds s₀ (Verified es a t)) := by
  let v := verifyArgs base t
  have step : Contract E (pcAt base 113) (pcAt base 114) (atSnap s₀ v)
      (holds s₀ (VerifyPost es a (sig64Of65 b) v)) := by
    rw [show pcAt base 114 = pcAt base 113 + 4#64 by unfold pcAt; bv_omega]
    exact call
  refine Contract.seq (block10 E im.good im.det s₀ base t.g t.sp t.fl t.V im.code ⟨trivial⟩)
    (Contract.seq step (fromHolds ?_))
  intro u h
  have src : u.g[22] = t.sp + 5#64 :=
    (h.regs 22 (by decide) (by decide)).trans (Mask.payloadPtr _ _ _ _ _ aligned)
  have dst : u.g[19] = t.g[19] :=
    (h.regs 19 (by decide) (by decide)).trans (Mask.args base t.g t.sp t.fl t.V).2.2.2
  have buf : SHA.Buffer u.V u.g[22] b := by
    rw [src]
    intro j
    rw [h.frame _ (inFrame t.sp j)]
    exact out j
  have run := Mask.result im.good im.det im.code (im.low 116 (by decide))
    (by rw [src,dst]; exact access) buf hi key attempt h.result
  refine Contract.conseq (fun _ p => p) run ?_
  rintro z ⟨w,r,hw⟩
  refine ⟨w,⟨r.sp.trans h.sp,?_,?_,?_⟩,hw⟩
  · intro j lo hi'
    refine (r.regs j lo hi').trans ((h.regs j (by omega) (by omega)).trans ?_)
    simp (disch := omega) [v,verifyArgs,block10_out,b10_g_109,b10_g_110,b10_g_111,
      b10_g_112,b10_g_113,IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands]
  · intro q hb hq
    exact (r.frame q (by rw [dst]; exact hq)).trans (h.frame q hb)
  · obtain ⟨bytes,buf',done'⟩ := r.output
    exact ⟨bytes, Eq.mp (congrArg (fun p => SHA.Buffer w.V p bytes) dst) buf', done'⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
