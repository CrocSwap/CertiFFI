module
public import OpenDoor.slice_sum_jump.Memory
public import OpenDoor.sum_i32.Proof
@[expose] public noncomputable section
namespace OpenDoor.slice_sum_jump
open CertiFFI.Card.Entry.CallSafety.Claim.Memory

/-- Sum of all elements of `sl.data[0 .. sl.len)` (delegates to `sum_i32` by tail jump). -/
def model (m : Mem) : BitVec 64 :=
  sum_i32.model { a := m.a } m.sl.len

private theorem narrow32_64 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x :=
  (BitVec.setWidth_setWidth_of_le x (by decide : 32 ≤ 64)).trans (BitVec.setWidth_eq x)

theorem result : Works code [OpenDoor.sum_i32.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed
    (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ _} c =>
    way0 c (jump3 c sum_i32.result (by rw [narrow32_64]; exact c.call.a_count.symm) (by simp [model]))
end OpenDoor.slice_sum_jump
end
