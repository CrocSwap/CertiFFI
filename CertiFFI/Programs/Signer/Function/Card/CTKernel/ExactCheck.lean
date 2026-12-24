/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ExactValues
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.MaskResult
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Verify

/-! The self-check and the masked copy, with the values of x0 and of the 65 bytes. `Mask.result` and `verify` keep only
`Finish`, which allows x0 = 0 without a reason. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem resultAt {E : Env} {base : BitVec 64} {s₀ : State}
    {es : EcdsaSpec} {a : Inputs} {i : Nat} {b : Bytes 65} {t : StateSnap}
    (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (small : (pcAt base 116).toNat < 2 ^ 55)
    (access : SHA.Copy.Access E s₀ t.g[22] t.g[19] 65)
    (buf : SHA.Buffer t.V t.g[22] b) (hi : i < 256)
    (key : es.secretValid a.sk = true)
    (attempt : es.attemptValid a.ctx a.sk a.msg (a.nonce i) b)
    (ret : t.g[0] = if es.verifyKeyOk a.sk a.msg (sig64Of65 b) then 1#64 else 0#64) :
    Contract E (pcAt base 114) (pcAt base 122) (atSnap s₀ t) (holds s₀ fun u => Result es a t u ∧
      u.g[0] = (if es.verifyKeyOk a.sk a.msg (sig64Of65 b) then 1#64 else 0#64) ∧
      SHA.Buffer u.V t.g[19] (maskBytes (es.verifyKeyOk a.sk a.msg (sig64Of65 b)) b)) := by
  let ok := es.verifyKeyOk a.sk a.msg (sig64Of65 b)
  let v := block11_out base t.g t.sp t.fl t.V
  obtain ⟨h0,h19,h22,h8⟩ := setup base t.g t.sp t.fl t.V
  have init : Loop v b ok 0 v := by
    apply start
    · rw [h22]
      exact buf
    · rw [h8]
      rfl
  have run := copy (b := b) (init := v) good det code small
    (by rw [h22,h19]; exact access) (value base t.g t.sp t.fl t.V ok ret)
  refine Contract.seq (establish (block11 E good det s₀ base t.g t.sp t.fl t.V code
    ⟨trivial⟩) init) (Contract.conseq (fun _ h => h) run ?_)
  rintro z ⟨u,h,atU⟩
  have x0 : u.g[0] = if es.verifyKeyOk a.sk a.msg (sig64Of65 b) then 1#64 else 0#64 := by
    rw [show u.g[0] = v.g[0] from h.saved 0 (by decide) (by decide) (by decide) (by decide),h0,ret]
  have bytes : SHA.Buffer u.V t.g[19] (maskBytes ok b) := by
    rw [← h19]
    exact fun j => h.written j j.isLt
  refine ⟨u, ⟨⟨h.stack,?_,?_,?_⟩,x0,bytes⟩, atU⟩
  · intro j lo hi'
    refine (h.saved j (by omega) (by omega) (by omega) (by omega)).trans ?_
    simp (disch := omega) [v,block11_out,b11_g_116,b11_g_115]
  · intro q hq
    exact h.frame q (by rw [h19]; exact hq)
  · refine ⟨maskBytes ok b,bytes,?_⟩
    rw [x0]
    exact Finish.masked hi key attempt

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask

namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {E : Env} {base : BitVec 64} {s₀ : State} {es : EcdsaSpec} {a : Inputs}
  {i : Nat} {b : Bytes 65} {t : StateSnap}

theorem verifyAt (im : Image E base) (aligned : t.sp.toNat % 16 = 0)
    (access : SHA.Copy.Access E s₀ (t.sp + 5#64) t.g[19] 65)
    (out : SHA.Buffer t.V (t.sp + 5#64) b) (hi : i < 256)
    (key : es.secretValid a.sk = true)
    (attempt : es.attemptValid a.ctx a.sk a.msg (a.nonce i) b)
    (call : VerifyCall E (pcAt base 113) s₀ es a (sig64Of65 b) (verifyArgs base t)) :
    Contract E (pcAt base 108) (pcAt base 122) (atSnap s₀ t) (holds s₀ fun u => Verified es a t u ∧
      u.g[0] = (if es.verifyKeyOk a.sk a.msg (sig64Of65 b) then 1#64 else 0#64) ∧
      SHA.Buffer u.V t.g[19] (maskBytes (es.verifyKeyOk a.sk a.msg (sig64Of65 b)) b)) := by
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
  have run := Mask.resultAt im.good im.det im.code (im.low 116 (by decide))
    (by rw [src,dst]; exact access) buf hi key attempt h.result
  refine Contract.conseq (fun _ p => p) run ?_
  rintro z ⟨w,⟨r,x0,bytes⟩,hw⟩
  refine ⟨w,⟨⟨r.sp.trans h.sp,?_,?_,?_⟩,x0,by rw [← dst]; exact bytes⟩,hw⟩
  · intro j lo hi'
    refine (r.regs j lo hi').trans ((h.regs j (by omega) (by omega)).trans ?_)
    simp (disch := omega) [v,verifyArgs,block10_out,b10_g_109,b10_g_110,b10_g_111,
      b10_g_112,b10_g_113,IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands]
  · intro q hb hq
    exact (r.frame q (by rw [dst]; exact hq)).trans (h.frame q hb)
  · obtain ⟨bytes',buf',done'⟩ := r.output
    exact ⟨bytes', Eq.mp (congrArg (fun p => SHA.Buffer w.V p bytes') dst) buf', done'⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
