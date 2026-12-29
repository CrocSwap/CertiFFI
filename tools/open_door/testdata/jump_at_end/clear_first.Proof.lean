module
public import OpenDoor.clear_first.Memory
@[expose] public noncomputable section
namespace OpenDoor.clear_first
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep IsaWitness.Std
/-- The first element is 0 afterwards, if there is one. The others stay. -/
def model (m : Mem) (_ : BitVec 64) : Mem := { m with d := m.d.set 0 0#64 }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  claim fun {_ _ s m0} l good det start call => by
  have count := call.d_count
  rw [arg_64 s 1 (by decide)] at count
  show Ended _ _ s m0 (model m0 s.regs.gpr[1]) s
  by_cases none_ : s.regs.gpr[1] = 0#64
  · have empty : m0.d = [] := List.eq_nil_of_length_eq_zero (by rw [count, none_]; rfl)
    exact way0 ⟨l, good, det, call⟩ none_ (by cases m0; simp_all [model]) s (initial s) start (startSnap s) rfl (fun _ _ _ => rfl) call.start (d_at s) rfl
  · have some_ : 0 < m0.d.length := by
      rw [count]; exact Nat.pos_of_ne_zero fun h => none_ (BitVec.eq_of_toNat_eq h)
    exact way1 ⟨l, good, det, call⟩ none_ some_ rfl s (initial s) start (startSnap s) rfl (fun _ _ _ => rfl) call.start (d_at s) rfl
end OpenDoor.clear_first
end
