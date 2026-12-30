module
public import OpenDoor.sample.Memory
@[expose] public noncomputable section
namespace OpenDoor.sample
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- All four fields are written: the low bits of the arguments, and channel 0. What was there before plays no part. -/
def model (m : Mem) (v u ok : BitVec 32) : Mem :=
  { m with r := { value := v, unit := u.setWidth 16, valid := ok.setWidth 8, channel := 0 } }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c _ _ _ => way0 c (by simp [model, BitVec.setWidth_setWidth_of_le])
end OpenDoor.sample
end
