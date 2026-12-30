module
public import OpenDoor.session.Memory
public import OpenDoor.start.Proof
public import OpenDoor.feed.Proof
@[expose] public noncomputable section
namespace OpenDoor.session
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- First element of `d`, or 0 if `n ≤ 0` (in which case `d` is empty). -/
def model (m : Mem) (_n : BitVec 32) (_limit : BitVec 64) : BitVec 64 :=
  m.d.getD 0 0#64
private theorem low32_or0 (x : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (0#32 ||| BitVec.setWidth 32 x)) = BitVec.setWidth 32 x := by
  rw [BitVec.zero_or, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
theorem result : Works code [OpenDoor.start.code, OpenDoor.feed.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove_at fun c =>
    way0 c (call7 c OpenDoor.start.result (way1 c (call11 c OpenDoor.feed.result (by rw [low32_or0, low32_or0]; exact c.d_count.symm)
      (way2 c (by simp [model, OpenDoor.start.model, OpenDoor.feed.model])))))
end OpenDoor.session
end
