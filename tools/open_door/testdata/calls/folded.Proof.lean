module
public import OpenDoor.folded.Memory
public import OpenDoor.fold.Proof
@[expose] public noncomputable section
namespace OpenDoor.folded
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `used` becomes the sum of the two numbers. The result is the second one. -/
def model (m : Mem) (a b : BitVec 64) : BitVec 64 × Mem := (b, { m with c := { m.c with used := a + b } })
theorem result : Works code [OpenDoor.fold.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun c _ _ => way0 c (call6 c OpenDoor.fold.result (way1 c (by
    simp [model, OpenDoor.fold.model])))
end OpenDoor.folded
end
