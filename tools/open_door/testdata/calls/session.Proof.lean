module
public import OpenDoor.session.Memory
public import OpenDoor.start.Proof
public import OpenDoor.feed.Proof
@[expose] public noncomputable section
namespace OpenDoor.session
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The first number of `d`, 0 if there is none. -/
def model (m : Mem) (_ _ : BitVec 64) : BitVec 64 := m.d.getD 0 0#64
theorem result : Works code [OpenDoor.start.code, OpenDoor.feed.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 64) none (value model) :=
  prove_at fun c => way0 c (call9 c OpenDoor.start.result (way1 c (call13 c OpenDoor.feed.result c.d_count.symm (way2 c (by
    simp [model, OpenDoor.start.model, OpenDoor.feed.model])))))
end OpenDoor.session
end
