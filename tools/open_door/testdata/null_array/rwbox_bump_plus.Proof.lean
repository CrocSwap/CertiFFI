module
public import OpenDoor.rwbox_bump_plus.Memory
public import OpenDoor.bump_first.Proof
@[expose] public noncomputable section
namespace OpenDoor.rwbox_bump_plus
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- Call `bump_first(b->v)` and return its result + 1, or 0 leaving memory unchanged if `b` is NULL. -/
def model (m : Mem) : BitVec 64 × After :=
  match m.b with
  | none => (0#64, { d := m.d })
  | some _ =>
    let r := bump_first.model { v := m.v.map fun y => { data := y.data, len := y.len }, d := m.d }
    (r.1 + 1#64, { d := r.2.d })

theorem result : Works code [OpenDoor.bump_first.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 16) none (value model) :=
  prove fun {_ _ _ m0} c => by
    cases hb : m0.b with
    | none => exact way0 c hb (by simp [model, hb])
    | some y => exact way1 c hb (next := call4 c bump_first.result (next := way2 c (by simp [model, hb])))
end OpenDoor.rwbox_bump_plus
end
