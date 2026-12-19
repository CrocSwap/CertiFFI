/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComputeFrame
public import CertiFFI.Card.Rules.Release.Export.TwoRunAluImm

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
variable {L : PublicBits} {r t : ArmFull.Regs}

def immKnown (L : PublicBits) (x : AddSubImm.Fields) : Prop :=
  ∀ j < width x.sf, source L true x.Rn j

def immLabels (L : PublicBits) (S : Bool) (x : AddSubImm.Fields) : PublicBits :=
  write (if S then flags L (immKnown L x) else L) (!S) x.Rd (resultBits x.sf (immKnown L x))

theorem immValue (h : L.Agree r t) (S op : Bool) (x : AddSubImm.Fields) (pub : immKnown L x) :
    AddSubImm.result S op x r = AddSubImm.result S op x t := by
  unfold AddSubImm.result
  by_cases hx : x.sf = 1#1
  · have eq : AddSubImm.op64 x.Rn r = AddSubImm.op64 x.Rn t := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      exact source_sp h _ hj (pub j (by simpa [width, hx] using hj))
    rw [ite_eq_left hx, ite_eq_left hx, eq]
  · have eq : AddSubImm.op32 x.Rn r = AddSubImm.op32 x.Rn t := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have e := source_sp h x.Rn (j := j) (by omega) (pub j (by simpa [width, hx] using hj))
      simp only [AddSubImm.op32, BitVec.getLsbD_setWidth, e]
    rw [ite_eq_right hx, ite_eq_right hx, eq]

theorem high32 (a b : BitVec 32) {j : Nat} (hj : 32 ≤ j) :
    (a.setWidth 64).getLsbD j = (b.setWidth 64).getLsbD j := by
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ hj]

/-- The actual immediate update reads SP at Rn=31. With flags set Rd=31
discards the result, and without flags it writes SP. -/
theorem addSubImm_agree (h : L.Agree r t) (S op : Bool) (x : AddSubImm.Fields) :
    (immLabels L S x).Agree (AddSubImm.writeResult S op x r) (AddSubImm.writeResult S op x t) := by
  unfold immLabels AddSubImm.writeResult
  apply writeDst_agree
  · cases S
    · exact h
    · exact flags_agree h (fun hk => congrArg Prod.snd (immValue h true op x hk))
  · intro j hj pub
    rcases pub with hi | hk
    · unfold width at hi
      unfold AddSubImm.result
      by_cases hx : x.sf = 1#1
      · rw [ite_eq_left hx] at hi
        omega
      · rw [ite_eq_right hx] at hi
        rw [ite_eq_right hx, ite_eq_right hx]
        exact high32 _ _ hi
    · rw [immValue h S op x hk]

theorem movz_agree (h : L.Agree r t) (x : MoveWide.Fields) :
    (write L false x.Rd (fun _ => True)).Agree
      (MoveWide.writeResult .MoveWideOp_Z x r) (MoveWide.writeResult .MoveWideOp_Z x t) := by
  unfold MoveWide.writeResult
  apply writeX_agree h
  intro j _ _
  unfold MoveWide.result
  split <;> rfl

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
