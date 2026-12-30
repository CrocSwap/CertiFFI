module
public import OpenDoor.nth_signed.Memory
@[expose] public noncomputable section
namespace OpenDoor.nth_signed
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Element `n`, a number with a sign. 0 if there is none. -/
def model (m : Mem) (n : BitVec 32) : BitVec 64 := if n.toInt < 0 then 0#64 else m.d.getD n.toNat 0#64
theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c x1 => by
    have len : m0.d.length = m0.l.count.toNat := c.call.d_count
    generalize e : BitVec.setWidth 32 x1 = n
    by_cases neg : n.toInt < 0
    · exact way0 c (by rw [e]; exact neg) (by rw [model, if_pos neg])
    by_cases big : m0.l.count ≤ n
    · have out : m0.d.length ≤ n.toNat := by rw [len]; exact BitVec.le_def.mp big
      exact way1 c (by rw [e]; exact neg) (by rw [e]; exact big)
        (by rw [model, if_neg neg, List.getD_eq_getElem?_getD, List.getElem?_eq_none out]; rfl)
    · have in_ : n.toNat < m0.d.length := by rw [len]; exact Nat.lt_of_not_le fun h => big (BitVec.le_def.mpr h)
      have pos : n.msb = false := by
        rw [BitVec.msb_eq_decide]; rw [BitVec.toInt_eq_toNat_cond] at neg; have := n.isLt; simp; split at neg <;> omega
      have wide : (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat = n.toNat := by
        rw [e, BitVec.signExtend_eq_setWidth_of_msb_false pos, BitVec.toNat_setWidth]; have := n.isLt; omega
      refine way2 c (by rw [e]; exact neg) (by rw [e]; exact big) (by rw [wide]; exact in_) ?_
      simp only [wide]
      rw [model, if_neg neg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem in_]; rfl
end OpenDoor.nth_signed
end
