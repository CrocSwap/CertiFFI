module
public import OpenDoor.checked_first_jump.Memory
public import OpenDoor.get_first_nn.Proof
@[expose] public noncomputable section
namespace OpenDoor.checked_first_jump
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- `get_first_nn(v)`, or 0 if `v` is NULL. -/
def model (m : Mem) : BitVec 64 :=
  match m.v with
  | none => 0#64
  | some y => get_first_nn.model { v := { data := y.data, len := y.len }, d := m.d }

theorem result : Works code [OpenDoor.get_first_nn.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c => by
    cases hv : m0.v with
    | none => exact way0 c hv (by simp [model, hv])
    | some y => exact way1 c hv (next := jump1 c get_first_nn.result hv (result := by simp [model, hv]))
end OpenDoor.checked_first_jump
end
