module
public import OpenDoor.tell.Memory
@[expose] public noncomputable section
namespace OpenDoor.tell
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Element 0 becomes `used` + 1, element 1 becomes `limit`. -/
def model (m : Mem) : After := { a := (m.a.set 0 (m.c.used + 1#64)).set 1 m.c.limit }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c => way0 c (by have := c.call.a_count; omega) (by have := c.call.a_count; omega) rfl
end OpenDoor.tell
end
