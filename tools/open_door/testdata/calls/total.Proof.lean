module
public import OpenDoor.total.Memory
public import OpenDoor.pair_sum.Proof
@[expose] public noncomputable section
namespace OpenDoor.total
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `used` becomes the sum of the two numbers. -/
def model (m : Mem) (a b : BitVec 64) : Mem := { m with c := { m.c with used := a + b } }
theorem result : Works code [OpenDoor.pair_sum.code] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun c _ _ => way0 c (call6 c OpenDoor.pair_sum.result (way1 c (by
    simp [model, OpenDoor.pair_sum.model])))
end OpenDoor.total
end
