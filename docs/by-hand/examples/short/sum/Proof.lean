module
public import OpenDoor.sum.Memory
@[expose] public noncomputable section
namespace OpenDoor.sum
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- The sum modulo 2^64. Each element counts as an unsigned number of 32 bits. -/
def total : List (BitVec 32) → BitVec 64
  | [] => 0
  | x :: xs => x.setWidth 64 + total xs
def model (m : Mem) : BitVec 64 := total m.d

theorem total_drop (xs : List (BitVec 32)) (i : Nat) (h : i < xs.length) :
    total (xs.drop i) = xs[i].setWidth 64 + total (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

/-- The loop: `so_far` is the sum before element i, and n rounds are left after this one. -/
theorem loop {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0) :
    ∀ (n i : Nat) (so_far : BitVec 64), i + 1 + n = m0.d.length →
      From6 plan E s m0 (so_far + total (m0.d.drop i)) m0 so_far i m0.d.length
  | 0, i, so_far, left => way3 c (by omega) (Nat.le_refl _) (by omega) (by
      rw [total_drop _ i (by omega), List.drop_eq_nil_of_le (by omega)]; simp [total])
  | n + 1, i, so_far, left => way2 c (by omega) (Nat.le_refl _) (by omega) (by
      rw [total_drop _ i (by omega), ← BitVec.add_assoc]
      exact loop c n (i + 1) _ (by omega))

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c => by
  have count := c.call.d_count
  by_cases none_ : m0.l.count = 0#32
  · exact way0 c none_ (by simp [model, total, List.eq_nil_of_length_eq_zero (count.trans (by rw [none_]; rfl))])
  · have some_ : m0.l.count.toNat ≠ 0 := fun h => none_ (BitVec.eq_of_toNat_eq h)
    have go := loop c (m0.d.length - 1) 0 0 (by omega)
    rw [count] at go
    exact way1 c none_ (by simpa [model] using go)
end OpenDoor.sum
