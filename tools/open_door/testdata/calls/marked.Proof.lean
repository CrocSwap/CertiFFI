module
public import OpenDoor.marked.Memory
public import OpenDoor.mark.Proof
@[expose] public noncomputable section
namespace OpenDoor.marked
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `used` becomes the low 8 bits of `b`, the result is the low 8 bits of `a`. -/
def model (m : Mem) (a b : BitVec 32) : BitVec 64 × Mem :=
  ((a.setWidth 8).setWidth 64, { m with c := { m.c with used := (b.setWidth 8).setWidth 64 } })
theorem result : Works code [OpenDoor.mark.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun c x1 x2 => way0 c (call5 c OpenDoor.mark.result (way1 c (by simp [model, OpenDoor.mark.model])))
end OpenDoor.marked
end
