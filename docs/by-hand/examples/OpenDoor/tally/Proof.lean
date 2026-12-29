import OpenDoor.tally.Memory

noncomputable section
namespace OpenDoor.tally
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false

/-- The sum of all elements, modulo 2^64. -/
def model (m : Mem) : BitVec 64 := m.d.foldl (· + ·) 0#64

variable {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem}

/-- The loop: x2 walks to the end, `k` rounds are still to come after this one. -/
theorem loop (c : Ctx plan E s m0) (k : Nat) : ∀ (i : Nat) (sum : BitVec 64), i + k + 1 = m0.d.length →
    From4 plan E s m0 ((m0.d.drop i).foldl (· + ·) sum) m0 sum i := by
  induction k with
  | zero =>
    intro i sum last
    refine way3 c (by omega) (by omega) ?_
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | succ k more =>
    intro i sum rest
    refine way2 c (by omega) (by omega) ?_
    rw [List.drop_eq_getElem_cons (by omega)]
    exact more (i + 1) _ (by omega)

theorem claimed : Claim model := by
  refine prove ?_
  intro plan E s m0 c
  by_cases empty : m0.d.length ≤ 0
  · exact way0 c empty (by rw [model, List.eq_nil_of_length_eq_zero (l := m0.d) (by omega)]; rfl)
  · exact way1 c empty (loop c (m0.d.length - 1) 0 _ (by omega))

/-- One call of `tally` gives the sum of the elements from x0 up to the address in x1, and changes no memory. -/
theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) := claimed

end OpenDoor.tally
end
