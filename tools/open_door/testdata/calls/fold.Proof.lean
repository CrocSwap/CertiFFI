module
public import OpenDoor.fold.Memory
@[expose] public noncomputable section
namespace OpenDoor.fold
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Element 0 becomes the sum of both, element 1 stays. -/
def model (m : Mem) : Mem := { m with a := m.a.set 0 (m.a.getD 0 0#64 + m.a.getD 1 0#64) }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c => by
    have hlen : m0.a.length = 2 := c.call.a_count
    have h0 : 0 < m0.a.length := by omega
    have h1 : 1 < m0.a.length := by omega
    exact way0 c h1 h0 (by simp [model, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1])
end OpenDoor.fold
end
