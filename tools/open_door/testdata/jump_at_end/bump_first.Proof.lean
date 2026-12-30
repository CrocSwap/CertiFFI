module
public import OpenDoor.bump_first.Memory
public import OpenDoor.bump.Proof
public import OpenDoor.first.Proof
@[expose] public noncomputable section
namespace OpenDoor.bump_first
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Increments the counter and returns the first number of the array, 0 when empty. -/
def model (m : Mem) : BitVec 64 × After := (m.d.getD 0 0#64, { c := { n := m.c.n + 1#32 } })
theorem result : Works code [OpenDoor.bump.code, OpenDoor.first.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 32) none (value model) :=
  prove fun c => way0 c (call4 c OpenDoor.bump.result (way1 c (jump8 c OpenDoor.first.result rfl)))
end OpenDoor.bump_first
end
