module
public import OpenDoor.start.Memory
@[expose] public noncomputable section
namespace OpenDoor.start
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Both fields are written: `used` is 0, `limit` is the argument. What was there before plays no part. -/
def model (m : Mem) (limit : BitVec 64) : Mem :=
  { m with c := { used := 0, limit := limit } }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c _ => way0 c rfl
end OpenDoor.start
end
