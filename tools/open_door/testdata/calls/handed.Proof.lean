module
public import OpenDoor.handed.Memory
public import OpenDoor.split.Proof
@[expose] public noncomputable section
namespace OpenDoor.handed
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The called function fills `a`; the result is `x` + 1. -/
def model (m : Mem) (x : BitVec 64) : BitVec 64 × Mem :=
  (x + 1#64, { m with a := [x >>> 32, ((x.setWidth 32).setWidth 64)] })
theorem result : Works code [OpenDoor.split.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 32) none (value model) :=
  prove fun c x => way0 c (call4 c OpenDoor.split.result (way1 c (by simp [model, OpenDoor.split.model])))
end OpenDoor.handed
end
