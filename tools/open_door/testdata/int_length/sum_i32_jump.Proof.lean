module
public import OpenDoor.sum_i32_jump.Memory
public import OpenDoor.sum_i32.Proof
@[expose] public noncomputable section
namespace OpenDoor.sum_i32_jump
open CertiFFI.Card.Entry.CallSafety.Claim.Memory

/-- Sum of all elements of `a` (delegates to `sum_i32` by tail jump). -/
def model (m : Mem) (n : BitVec 32) : BitVec 64 :=
  sum_i32.model { a := m.a } n

theorem result : Works code [OpenDoor.sum_i32.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed
    (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ _ _} c =>
    jump0 c sum_i32.result c.a_count.symm (by simp [model])
end OpenDoor.sum_i32_jump
end
