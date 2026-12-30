module
public import OpenDoor.nth.Memory
@[expose] public noncomputable section
namespace OpenDoor.nth
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Element `n`, 0 if there is none. -/
def model (m : Mem) (n : BitVec 32) : BitVec 64 := m.d.getD n.toNat 0#64
theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c x1 => by
    have len : m0.d.length = m0.l.count.toNat := c.call.d_count
    generalize e : BitVec.setWidth 32 x1 = n
    by_cases big : m0.l.count ≤ n
    · have out : m0.d.length ≤ n.toNat := by rw [len]; exact BitVec.le_def.mp big
      exact way0 c (by rw [e]; exact big) (by rw [model, List.getD_eq_getElem?_getD, List.getElem?_eq_none out]; rfl)
    · have in_ : n.toNat < m0.d.length := by rw [len]; exact Nat.lt_of_not_le fun h => big (BitVec.le_def.mpr h)
      have wide : (BitVec.setWidth 64 (BitVec.setWidth 32 x1)).toNat = n.toNat := by
        rw [e, BitVec.toNat_setWidth]; have := n.isLt; omega
      refine way1 c (by rw [e]; exact big) (by rw [wide]; exact in_) ?_
      simp only [wide]
      rw [model, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem in_]; rfl
end OpenDoor.nth
end
