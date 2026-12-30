module
public import OpenDoor.feed.Memory
@[expose] public noncomputable section
namespace OpenDoor.feed
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Adds the first element of `d` to `used`, or adds 0 if `n ≤ 0` (in which case `d` is empty). -/
def model (m : Mem) (_n : BitVec 32) : After :=
  { c := { m.c with used := m.c.used + m.d.getD 0 0#64 } }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    have hlen : m0.d.length = (BitVec.setWidth 32 s.regs.gpr[2]).toInt.toNat := c.d_count
    by_cases hle : (BitVec.setWidth 32 s.regs.gpr[2]).toInt ≤ (0#32).toInt
    · have hnil : m0.d = [] := List.eq_nil_of_length_eq_zero (by rw [hlen]; change (BitVec.setWidth 32 s.regs.gpr[2]).toInt ≤ 0 at hle; omega)
      exact way0 c hle (by simp [model, hnil])
    · have hpos : 0 < m0.d.length := by rw [hlen]; change ¬ (BitVec.setWidth 32 s.regs.gpr[2]).toInt ≤ 0 at hle; omega
      exact way1 c hle hpos (by simp [model, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos])
end OpenDoor.feed
end
