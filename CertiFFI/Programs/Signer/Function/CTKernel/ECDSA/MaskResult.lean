/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.MaskLoop
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.MaskEntry
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Values

/-! From the verification return at word 114 through the conditional
copy to the shared register-restoration block at word 122. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Result (es : EcdsaSpec) (a : Inputs) (t u : StateSnap) : Prop where
  sp : u.sp = t.sp
  regs : ∀ j : Fin 31, 26 ≤ j.val → j.val < 28 → u.g[j.val] = t.g[j.val]
  frame : ∀ q, 65 ≤ (q - t.g[19]).toNat → u.V q = t.V q
  output : ∃ b : Bytes 65, SHA.Buffer u.V t.g[19] b ∧ Finish es a u.g[0] b

theorem result {E : Env} {base : BitVec 64} {s₀ : State}
    {es : EcdsaSpec} {a : Inputs} {i : Nat} {b : Bytes 65} {t : StateSnap}
    (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (small : (pcAt base 116).toNat < 2 ^ 55)
    (access : SHA.Copy.Access E s₀ t.g[22] t.g[19] 65)
    (buf : SHA.Buffer t.V t.g[22] b) (hi : i < 256)
    (key : es.secretValid a.sk = true)
    (attempt : es.attemptValid a.ctx a.sk a.msg (a.nonce i) b)
    (ret : t.g[0] = if es.verifyKeyOk a.sk a.msg (sig64Of65 b) then 1#64 else 0#64) :
    Contract E (pcAt base 114) (pcAt base 122) (atSnap s₀ t) (holds s₀ (Result es a t)) := by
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
  refine ⟨u, ⟨h.stack,?_,?_,?_⟩, atU⟩
  · intro j lo hi'
    refine (h.saved j (by omega) (by omega) (by omega) (by omega)).trans ?_
    simp (disch := omega) [v,block11_out,b11_g_116,b11_g_115]
  · intro q hq
    exact h.frame q (by rw [h19]; exact hq)
  · refine ⟨maskBytes ok b,?_,?_⟩
    · rw [← h19]
      exact fun j => h.written j j.isLt
    · rw [show u.g[0] = v.g[0] from h.saved 0 (by decide) (by decide) (by decide)
        (by decide),h0,ret]
      exact Finish.masked hi key attempt

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask
end
