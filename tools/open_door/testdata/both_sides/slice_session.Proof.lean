module
public import OpenDoor.slice_session.Memory
public import OpenDoor.start.Proof
public import OpenDoor.feed.Proof
@[expose] public noncomputable section
namespace OpenDoor.slice_session
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- First element of `d`, or 0 if `sl.len ≤ 0` (in which case `d` is empty). -/
def model (m : Mem) (_limit : BitVec 64) : BitVec 64 :=
  m.d.getD 0 0#64
private theorem narrow32_64 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x :=
  (BitVec.setWidth_setWidth_of_le x (by decide : 32 ≤ 64)).trans (BitVec.setWidth_eq x)
theorem result : Works code [OpenDoor.start.code, OpenDoor.feed.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun c _ =>
    way0 c (call5 c OpenDoor.start.result (way1 c (call9 c OpenDoor.feed.result (by rw [narrow32_64]; exact c.call.d_count.symm)
      (way2 c (by simp [model, OpenDoor.start.model, OpenDoor.feed.model])))))
end OpenDoor.slice_session
end
