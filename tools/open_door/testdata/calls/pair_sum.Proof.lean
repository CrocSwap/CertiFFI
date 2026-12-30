module
public import OpenDoor.pair_sum.Memory
@[expose] public noncomputable section
namespace OpenDoor.pair_sum
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The sum of the two numbers. -/
def model (m : Mem) : BitVec 64 := m.d.getD 0 0#64 + m.d.getD 1 0#64
theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c => by
    have hlen : m0.d.length = 2 := c.call.d_count
    have h0 : 0 < m0.d.length := by omega
    have h1 : 1 < m0.d.length := by omega
    exact way0 c h1 (by simp [model, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1])
end OpenDoor.pair_sum
end
