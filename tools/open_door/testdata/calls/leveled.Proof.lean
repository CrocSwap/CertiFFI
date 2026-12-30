module
public import OpenDoor.leveled.Memory
public import OpenDoor.level.Proof
@[expose] public noncomputable section
namespace OpenDoor.leveled
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `used` and the result are `x`. -/
def model (m : Mem) (x : BitVec 64) : BitVec 64 × Mem :=
  (x, { m with c := { m.c with used := x } })
theorem result : Works code [OpenDoor.level.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 96) none (value model) :=
  prove fun c x => way0 c (call5 c OpenDoor.level.result (way1 c (by simp [model, OpenDoor.level.model])))
end OpenDoor.leveled
end
