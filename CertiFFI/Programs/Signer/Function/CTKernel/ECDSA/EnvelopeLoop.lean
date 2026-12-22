/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Continuation
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeRegion
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeStep

/-! The scrub loop preserves the return value, the outer frame and every
byte outside its scratch window. The written prefix grows by 16 bytes. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignEnvelopeBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

open Walk.CalleeFrame

structure Image (E : Env) (base : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base
  low : ∀ i, i < Gen.CtEcdsaSignEnvelope.count → (pcAt base i).toNat < 2^55

def bot (t : StateSnap) := t.sp - 4096#64

structure Loop (t : StateSnap) (i : Nat) (u : StateSnap) : Prop where
  stack : u.sp = bot t
  saved : ∀ j : Fin 31, j.val ≠ 1 → j.val ≠ 2 → u.g[j.val] = t.g[j.val]
  ptr : u.g[1] = bot t + BitVec.ofNat 64 (16 * i)
  rem : u.g[2] = BitVec.ofNat 64 (16*(256 - i))
  clear : ∀ j, j < 16 * i → u.V (bot t + BitVec.ofNat 64 j) = some 0#8
  frame : ∀ q, 4096 ≤ (q - bot t).toNat → u.V q = t.V q

variable {E : Env} {base : BitVec 64} {s₀ : State} {t u : StateSnap} {i : Nat}

/-- The caller can always take its first step after the inner RET.
This supplies lookahead only. The scrub still starts at word 8. -/
theorem Image.advance (im : Image E base) :
    Timed 1 E (pcAt base 8) (pcAt base 9) (fun _ => True) (fun _ => True) := by
  apply Timed.ofSnapshots
  intro s g sp V
  exact ⟨_,block1Prefix E im.good im.det s base g sp none V im.code ⟨trivial⟩ 1
    (by decide) (by decide)⟩

theorem first (base : BitVec 64) (t : StateSnap) :
    Loop t 0 (block1_out base t.g t.sp t.fl t.V) := by
  obtain ⟨sp,p,c⟩ := allocate base t.g t.sp t.fl t.V
  exact ⟨sp,allocateRegs base t.g t.sp t.fl t.V,p.trans (sp.trans (BitVec.add_zero _).symm),
    c,fun j hj => by omega,fun _ _ => rfl⟩

theorem step (base : BitVec 64) (h : Loop t i u) (hi : i < 256)
    (budget : ByteBudget E s₀ (bot t) 4096) :
    Block2Ok E s₀ base u.g u.sp u.fl u.V ∧
    Loop t (i+1) (block2_out base u.g u.sp u.fl u.V) ∧
    condHolds 1#4 (b2_fl_13 base u.g u.sp u.fl u.V) = (255 - i != 0) := by
  obtain ⟨r,flag⟩ := count base u.g u.sp u.fl u.V (255 - i) (by omega)
    (by rw [h.rem,show 255 - i+1 = 256 - i by omega])
  refine ⟨?_,⟨h.stack,?_,?_,?_,?_,?_⟩,flag⟩
  · constructor <;> simp (disch := decide) [baseOf,read64,h.ptr]
    · exact budget.write _ _ (by omega)
    · rw [show 16 * i = 8*(2 * i) by omega]
      exact budget.align8_at _
  · exact fun j a b => (wipeRegs base u.g u.sp u.fl u.V j a b).trans (h.saved j a b)
  · rw [cursor,h.ptr,BitVec.add_assoc,← BitVec.ofNat_add,Nat.mul_succ]
  · rw [r,show 256-(i+1) = 255 - i by omega]
  · intro j hj
    rw [pair,h.ptr]
    unfold Walk.patch
    split
    · rfl
    · apply h.clear
      rename_i outside
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at outside
      omega
  · intro q hq
    rw [pair,h.ptr]
    unfold Walk.patch
    rw [ite_eq_right]
    · exact h.frame q hq
    · simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at hq ⊢
      omega

theorem scrub (im : Image E base) (budget : ByteBudget E s₀ (bot t) 4096) :
    Contract E (pcAt base 8) (pcAt base 14) (atSnap s₀ t) (holds s₀ (Loop t 256)) := by
  have low : (Walk.Table.destination (pcAt base 13) 524286#19).toNat < 2^55 := by
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 11 _ (by decide +kernel)]
    exact im.low 11 (by decide)
  refine Contract.seq (establish (block1 E im.good im.det s₀ base t.g t.sp t.fl t.V
    im.code ⟨trivial⟩) (first base t)) ?_
  refine Walk.RegionLoop.contract_dowhile E (pcAt base 11) (pcAt base 14)
    (fun k => holds s₀ (Loop t (255-k))) _ 255 ?_ ?_
  · intro k hk
    apply fromHolds
    intro v h
    obtain ⟨ok,post,flag⟩ := step base h (by omega) budget
    rw [show 255-k = 255-(k+1)+1 by omega]
    exact establish (block2_taken E im.good im.det s₀ base v.g v.sp v.fl v.V im.code ok low
      (flag.trans (by simp; omega))) post
  · apply fromHolds
    intro v h
    obtain ⟨ok,post,flag⟩ := step base h (by omega) budget
    exact establish (block2_fall E im.good im.det s₀ base v.g v.sp v.fl v.V im.code ok low flag) post

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
