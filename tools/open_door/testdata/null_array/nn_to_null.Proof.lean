module
public import OpenDoor.nn_to_null.Memory
public import OpenDoor.get_first.Proof
@[expose] public noncomputable section
namespace OpenDoor.nn_to_null
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- Tail-call `get_first` with a non-NULL vector pointer. -/
def model (m : Mem) : BitVec 64 :=
  get_first.model { v := some { data := m.v.data, len := m.v.len }, d := m.d }

theorem result : Works code [OpenDoor.get_first.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c => by
    exact jump0 c get_first.result (by simp [model])
end OpenDoor.nn_to_null
end
