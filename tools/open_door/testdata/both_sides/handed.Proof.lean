module
public import OpenDoor.handed.Memory
public import OpenDoor.head.Proof
public import OpenDoor.split.Proof
@[expose] public noncomputable section
namespace OpenDoor.handed
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- Writes `a[0]` with `t` (first element of `d`, or 0 if `n ≤ 0`) and `a[1]` with the low 32 bits of `t`. -/
def model (m : Mem) (_n : BitVec 32) : After :=
  let t := m.d.getD 0 0#64
  { a := [t, (t.setWidth 32).setWidth 64] }
private theorem low32_or0 (x : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (0#32 ||| BitVec.setWidth 32 x)) = BitVec.setWidth 32 x := by
  rw [BitVec.zero_or, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
theorem result : Works code [OpenDoor.head.code, OpenDoor.split.code] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 32) none (value model) :=
  prove_at fun c =>
    way0 c (call6 c OpenDoor.head.result (by rw [low32_or0]; exact c.d_count.symm)
      (way1 c (call10 c OpenDoor.split.result (way2 c (by simp [model, OpenDoor.head.model, OpenDoor.split.model])))))
end OpenDoor.handed
end
