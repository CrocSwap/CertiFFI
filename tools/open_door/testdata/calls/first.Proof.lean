module
public import OpenDoor.first.Memory
@[expose] public noncomputable section
namespace OpenDoor.first
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The first number, 0 for an empty array. -/
def model (m : Mem) : BitVec 64 := m.d.getD 0 0#64
theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c => by
    have len := c.call.d_count
    by_cases z : m0.v.len = 0#64
    · refine way0 c z ?_
      have e : m0.d = [] := List.length_eq_zero_iff.mp (len.trans (by rw [z]; rfl))
      rw [z, model, e]; rfl
    · have pos : 0 < m0.d.length := by
        rw [len]; exact Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq e)
      exact way1 c z pos (by simp [model, List.getD_eq_getElem?_getD, pos])
end OpenDoor.first
end
