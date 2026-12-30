module
public import OpenDoor.report.Memory
public import OpenDoor.start.Proof
public import OpenDoor.tell.Proof
@[expose] public noncomputable section
namespace OpenDoor.report
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Element 0 becomes 1, element 1 becomes `limit`, and `limit` is the result. -/
def model (m : Mem) (limit : BitVec 64) : BitVec 64 × Mem := (limit, { m with a := (m.a.set 0 1#64).set 1 limit })
theorem result : Works code [OpenDoor.start.code, OpenDoor.tell.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun c _ => way0 c (call6 c OpenDoor.start.result (way1 c (call9 c OpenDoor.tell.result c.call.a_count (way2 c (by
    simp [model, OpenDoor.start.model, OpenDoor.tell.model])))))
end OpenDoor.report
end
