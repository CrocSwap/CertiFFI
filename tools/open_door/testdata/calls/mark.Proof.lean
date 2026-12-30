module
public import OpenDoor.mark.Memory
@[expose] public noncomputable section
namespace OpenDoor.mark
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The low 8 bits of both numbers. -/
def model (m : Mem) (a b : BitVec 32) : Mem :=
  { m with t := [a.setWidth 8, b.setWidth 8] }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c x1 x2 => way0 c (by
    dsimp only [model]
    simp [BitVec.setWidth_setWidth_of_le])
end OpenDoor.mark
end
