/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopJoin

/-! Specialize the recorded return join to a model on consumed prefixes.
The first stopping input is read during the last visit. Only completed
back edges contribute to the prefix before that visit. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

variable {α β : Type}

def testAt (hit : α → Bool) (xs : List α) (i : Nat) : Bool :=
  if h : i < xs.length then hit xs[i] else false

def visits (hit : α → Bool) (xs : List α) : Nat :=
  min xs.length (firstHit (testAt hit xs) xs.length + 1)

theorem visits_full (xs : List α) : visits (fun _ => false) xs = xs.length := by
  let t := testAt (fun _ => false) xs
  have lower : xs.length ≤ firstHit t xs.length := by
    apply Classical.byContradiction
    intro h
    have found := firstHit_found (Nat.lt_of_not_ge h)
    simp [t, testAt] at found
  change min xs.length (firstHit t xs.length + 1) = _
  omega

private theorem cleanTake {xs : List α} {hit : α → Bool} {i : Nat}
    (hi : i < visits hit xs) : ∀ a ∈ xs.take i, hit a = false := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [List.length_take] at hj
  unfold visits at hi
  have hj' : j < firstHit (testAt hit xs) xs.length := by omega
  rw [List.getElem_take]
  simpa only [testAt, dite_eq_left (show j < xs.length by omega)] using firstHit_prior hj'

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc head : BitVec 64} {pre : State → Prop} {skipCost enterCost : Nat}

/-- Cost and control are both derived from the same reached paths. A stop
before exhaustion must justify the model for every unread suffix. -/
theorem foldReturn (xs : List α) (inv f : List α → β) (zero : β)
    (hit : α → Bool) (next stopped : β → α → β)
    (atHead : Nat → β → State → Prop) (post : β → State → Prop)
    (d finalCost : Nat → Nat)
    (init : zero = inv [])
    (step : ∀ p a, (∀ b ∈ p, hit b = false) →
      if hit a then ∀ tail, stopped (inv p) a = f ((p ++ [a]) ++ tail)
      else next (inv p) a = inv (p ++ [a]))
    (exitEq : ∀ p, (∀ b ∈ p, hit b = false) → inv p = f p)
    (skip : xs.length = 0 → ReturnedN plan E scope skipCost pc pre (post zero))
    (enter : 0 < xs.length →
      RecordedContractN plan E scope enterCost pc head pre (atHead 0 zero))
    (back : ∀ i, ∀ hi : i + 1 < xs.length, hit (xs[i]'(by omega)) = false → ∀ acc,
      RecordedContractN plan E scope (d i) head head (atHead i acc)
        (atHead (i+1) (next acc (xs[i]'(by omega)))))
    (last : ∀ i, ∀ hi : i + 1 = xs.length, hit (xs[i]'(by omega)) = false → ∀ acc,
      ReturnedN plan E scope (finalCost i) head (atHead i acc)
        (post (next acc (xs[i]'(by omega)))))
    (stop : ∀ i, ∀ hi : i < xs.length, hit xs[i] = true → ∀ acc,
      ReturnedN plan E scope (finalCost i) head (atHead i acc) (post (stopped acc xs[i]))) :
    ReturnedN plan E scope (returnCost skipCost enterCost d finalCost (visits hit xs))
      pc pre (post (f xs)) := by
  refine joinReturn (head := head) (fun i => atHead i (inv (xs.take i)))
    (visits hit xs) d finalCost ?_ ?_ ?_ ?_
  · intro empty
    have h : xs.length = 0 := by unfold visits at empty; omega
    have eq : f xs = zero := by
      rw [List.length_eq_zero_iff.mp h, ← exitEq [] (by simp), init]
    rw [eq]
    exact skip h
  · intro pos
    have h : 0 < xs.length := by unfold visits at pos; omega
    simpa only [List.take_zero, init] using enter h
  · intro i more
    have clean := cleanTake (show i < visits hit xs by omega)
    unfold visits at more
    have hi : i < xs.length := by omega
    have before : i < firstHit (testAt hit xs) xs.length := by omega
    have miss : hit xs[i] = false := by
      simpa only [testAt, dite_eq_left hi] using firstHit_prior before
    have eq := step (xs.take i) xs[i] clean
    simp only [miss, Bool.false_eq_true, ↓reduceIte] at eq
    rw [List.take_succ_eq_append_getElem hi, ← eq]
    exact back i (by omega) miss _
  · intro i final
    have clean := cleanTake (show i < visits hit xs by omega)
    unfold visits at final
    have hi : i < xs.length := by omega
    have eq := step (xs.take i) xs[i] clean
    cases h : hit xs[i] with
    | true =>
      simp only [h, ↓reduceIte] at eq
      have endEq := eq (xs.drop (i+1))
      rw [← List.take_succ_eq_append_getElem hi, List.take_append_drop] at endEq
      rw [← endEq]
      exact stop i hi h _
    | false =>
      have exhausted : i+1 = xs.length := by
        apply Classical.byContradiction
        intro ne
        have k : firstHit (testAt hit xs) xs.length = i := by omega
        have found := firstHit_found (show firstHit (testAt hit xs) xs.length < xs.length by omega)
        rw [k, testAt, dite_eq_left hi, h] at found
        contradiction
      simp only [h, Bool.false_eq_true, ↓reduceIte] at eq
      have full : xs.take i ++ [xs[i]] = xs := by
        rw [← List.take_succ_eq_append_getElem hi, exhausted, List.take_length]
      have clear : ∀ b ∈ xs, hit b = false := by
        intro b hb
        rw [← full] at hb
        rcases List.mem_append.mp hb with left | right
        · exact clean b left
        · rw [List.mem_singleton.mp right]; exact h
      rw [full, exitEq xs clear] at eq
      rw [← eq]
      exact last i exhausted h _

end CertiFFI.Card.Entry.CallSafety.Loop
end
