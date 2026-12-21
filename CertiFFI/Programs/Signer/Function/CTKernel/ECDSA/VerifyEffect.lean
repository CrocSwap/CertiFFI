/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyDecode
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyFinish

/-! Separate the output from nested stack writes. Keep the live local slots and the external frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

structure Effect (t : StateSnap) (k n : Nat) (u : StateSnap) : Prop extends Restored t u where
  locals : ∀ i m, i+m ≤ 496 → i+m ≤ k ∨ k+n ≤ i →
    Same t.V u.V (t.sp + BitVec.ofNat 64 i) m
  outside : ∀ q, beyond (t.sp + 496#64) q → u.V q = t.V q

structure Written (s : State) (t : StateSnap) (k : Nat) (x : Limbs4) (u : StateSnap) : Prop
    extends Effect t k 32 u where
  result : Reads s u.V (t.sp + BitVec.ofNat 64 k) x

variable {E : Env} {s : State} {v t u : StateSnap} {k n : Nat}

theorem Live.after (h : Live s v t) (e : Effect t k n u) (fit : k+n ≤ 432) : Live s v u := by
  refine h.step e.sp (fun j lo hi => e.regs j (by omega) (by omega))
    (e.locals 432 64 (by decide) (.inr fit)) ?_
  intro q b
  apply e.outside
  rwa [h.sp,show v.sp - 496#64 + 496#64 = v.sp by bv_omega]

theorem Effect.move {x : Limbs4} (e : Effect t k n u) (i : Nat)
    (fit : i+32 ≤ 496) (sep : i+32 ≤ k ∨ k+n ≤ i)
    (h : Reads s t.V (t.sp + BitVec.ofNat 64 i) x) :
    Reads s u.V (u.sp + BitVec.ofNat 64 i) x := by
  rw [e.sp]; exact h.move (e.locals i 32 fit sep)

theorem nestedOutside {q sp : BitVec 64} (h : beyond (sp + 496#64) q)
    (n : Nat) (fit : n ≤ 3312) : n ≤ (q - (sp - BitVec.ofNat 64 n)).toNat := by
  unfold beyond at h
  rw [show q - (sp - BitVec.ofNat 64 n) =
    (q - (sp + 496#64 - 3808#64)) - BitVec.ofNat 64 (3312-n) by
      have e := congrArg (BitVec.ofNat 64) (show 3312-n+n=3312 by omega)
      rw [BitVec.ofNat_add] at e
      bv_omega,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have := (q - (sp + 496#64 - 3808#64)).isLt
  omega

theorem writeResult (r : Restored t u) (stack : ByteBudget E s t.sp 496)
    (n k : Nat) (depth : n ≤ 3312) (fit : k+32 ≤ 432) (x : Limbs4)
    (w : Walk.Bytes) (scratch : ∀ q, n ≤ (q - (t.sp - BitVec.ofNat 64 n)).toNat → w q = t.V q)
    (out : u.V = put w (t.sp + BitVec.ofNat 64 k) x) : Written s t k x u := by
  refine ⟨⟨r,?_,?_⟩,?_⟩
  · intro i m bound sep j hj
    rw [out,putOther w t.sp x k i m (by omega) bound sep j hj]
    apply scratch
    rw [show t.sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j - (t.sp - BitVec.ofNat 64 n) =
      BitVec.ofNat 64 (i+j+n) by simp only [BitVec.ofNat_add]; bv_omega,BitVec.toNat_ofNat]
    omega
  · intro q h
    have far := outside h k 32 (by omega)
    rw [show t.sp + 496#64 - 496#64 = t.sp by bv_omega] at far
    rw [out,offPut x far]
    exact scratch q (nestedOutside h n depth)
  · rw [out]; exact putHere stack k (by omega) _ _

theorem Live.nested (h : Live s v t) (a : VerifyAccess E s v) (n j : Nat)
    (fit : 16*j+n = 3312) : ByteBudget E s (t.sp - BitVec.ofNat 64 n) n := by
  have child := a.stack.slice j n (by omega)
  rw [h.sp]
  rw [show v.sp - 3808#64 + BitVec.ofNat 64 (16*j) =
    v.sp - 496#64 - BitVec.ofNat 64 n by
    have e := congrArg (BitVec.ofNat 64) fit
    rw [BitVec.ofNat_add] at e
    bv_omega] at child
  exact child

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
