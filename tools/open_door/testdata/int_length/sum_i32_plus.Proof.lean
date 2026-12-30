module
public import OpenDoor.sum_i32_plus.Memory
public import OpenDoor.sum_i32.Proof
@[expose] public noncomputable section
namespace OpenDoor.sum_i32_plus
open CertiFFI.Card.Entry.CallSafety.Claim.Memory

/-- Sum of all elements of `a` plus 1 (1 if `n ≤ 0`). -/
def model (m : Mem) (n : BitVec 32) : BitVec 64 :=
  sum_i32.model { a := m.a } n + 1#64

theorem result : Works code [OpenDoor.sum_i32.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed
    (fun _ _ _ => 16) none (value model) :=
  prove_at fun {_ _ _ _} c =>
    way0 c (call2 c sum_i32.result c.a_count.symm (way1 c (by simp [model])))
end OpenDoor.sum_i32_plus
end
