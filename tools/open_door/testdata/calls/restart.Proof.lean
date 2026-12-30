module
public import OpenDoor.restart.Memory
@[expose] public noncomputable section
namespace OpenDoor.restart
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `used` and `rounds` are 0 afterwards, `limit` stays. -/
def model (m : Mem) : Mem := { m with c := { m.c with used := 0, rounds := 0 } }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c => way0 c rfl
end OpenDoor.restart
end
