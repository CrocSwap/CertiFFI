module
public import OpenDoor.halves.Memory
public import OpenDoor.split.Proof
@[expose] public noncomputable section
namespace OpenDoor.halves
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `used` becomes the upper half of `x`, the result is the lower half. -/
def model (m : Mem) (x : BitVec 64) : BitVec 64 × Mem :=
  (((x.setWidth 32).setWidth 64), { m with c := { m.c with used := x >>> 32 } })
theorem result : Works code [OpenDoor.split.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun c x => way0 c (call5 c OpenDoor.split.result (way1 c (by simp [model, OpenDoor.split.model])))
end OpenDoor.halves
end
