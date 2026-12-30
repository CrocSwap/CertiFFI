module
public import OpenDoor.twice.Memory
public import OpenDoor.first.Proof
@[expose] public noncomputable section
namespace OpenDoor.twice
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Twice what `first` says. -/
def model (m : Mem) : BitVec 64 := OpenDoor.first.model { v := { data := m.v.data, len := m.v.len }, d := m.d } <<< (1 : Nat)
theorem result : Works code [OpenDoor.first.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 16) none (value model) :=
  prove fun c => way0 c (call2 c OpenDoor.first.result (next := way1 c rfl))
end OpenDoor.twice
end
