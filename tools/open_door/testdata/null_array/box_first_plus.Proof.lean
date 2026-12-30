module
public import OpenDoor.box_first_plus.Memory
public import OpenDoor.get_first.Proof
@[expose] public noncomputable section
namespace OpenDoor.box_first_plus
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- `get_first(b->v) + 1`, or 0 if `b` is NULL. -/
def model (m : Mem) : BitVec 64 :=
  match m.b with
  | none => 0#64
  | some _ => get_first.model { v := m.v.map fun y => { data := y.data, len := y.len }, d := m.d } + 1#64

theorem result : Works code [OpenDoor.get_first.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 16) none (value model) :=
  prove fun {_ _ _ m0} c => by
    cases hb : m0.b with
    | none => exact way0 c hb (by simp [model, hb])
    | some y => exact way1 c hb (next := call4 c get_first.result (next := way2 c (by simp [model, hb])))
end OpenDoor.box_first_plus
end
