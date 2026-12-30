module
public import OpenDoor.bump.Memory
@[expose] public noncomputable section
namespace OpenDoor.bump
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Increments the counter by 1. -/
def model (m : Mem) : Mem := { m with c := { m.c with n := m.c.n + 1#32 } }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c => way0 c rfl
end OpenDoor.bump
end
