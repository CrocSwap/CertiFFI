module
public import OpenDoor.clear.Memory
@[expose] public noncomputable section
namespace OpenDoor.clear
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Puts 0 into element 0, if there is one. -/
def model (m : Mem) (_ : BitVec 64) : Mem := { m with a := m.a.set 0 0#64 }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    have len := c.a_count
    by_cases z : s.regs.gpr[1] = 0#64
    · refine way0 c z ?_
      have e : m0.a = [] := List.length_eq_zero_iff.mp (len.trans (by rw [z]; rfl))
      show ({ m0 with a := m0.a.set 0 0#64 } : Mem) = m0
      cases m0; simp_all
    · exact way1 c z (by rw [len]; exact Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq e)) rfl
end OpenDoor.clear
end
