module
public import OpenDoor.kept.Memory
public import OpenDoor.start.Proof
public import OpenDoor.head.Proof
@[expose] public noncomputable section
namespace OpenDoor.kept
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- Sets `c.used` to zero-extended `x`, `c.limit` to 3, and returns the first element of `d` (or 0 if `n ≤ 0`). -/
def model (m : Mem) (_n : BitVec 32) (x : BitVec 32) : BitVec 64 × After :=
  (m.d.getD 0 0#64, { c := { used := x.setWidth 64, limit := 3#64 } })
private theorem low32_or0 (x : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (0#32 ||| BitVec.setWidth 32 x)) = BitVec.setWidth 32 x := by
  rw [BitVec.zero_or, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
theorem result : Works code [OpenDoor.start.code, OpenDoor.head.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 64) none (value model) :=
  prove_at fun c =>
    way0 c (call9 c OpenDoor.start.result (way1 c (jump18 c OpenDoor.head.result
      (by rw [low32_or0, low32_or0]; exact c.d_count.symm)
      (by simp [model, OpenDoor.start.model, OpenDoor.head.model, BitVec.zero_or]))))
end OpenDoor.kept
end
