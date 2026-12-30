module
public import OpenDoor.reset_count.Memory
public import OpenDoor.zero_count.Proof
@[expose] public noncomputable section
namespace OpenDoor.reset_count
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `n` and `last` are 0 afterwards, `id` stays. -/
def model (m : Mem) : Mem := { m with c := { m.c with n := 0, last := 0 } }
theorem result : Works code [OpenDoor.zero_count.code] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 16) none (value model) :=
  prove fun c => way0 c (call2 c OpenDoor.zero_count.result (way1 c rfl))
end OpenDoor.reset_count
end
