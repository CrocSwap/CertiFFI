module
public import OpenDoor.box_first.Memory
public import OpenDoor.first.Proof
@[expose] public noncomputable section
namespace OpenDoor.box_first
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The first number of the boxed array, 0 when empty. -/
def model (m : Mem) : BitVec 64 := m.d.getD 0 0#64
theorem result : Works code [OpenDoor.first.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c => way0 c (jump1 c OpenDoor.first.result rfl)
end OpenDoor.box_first
end
