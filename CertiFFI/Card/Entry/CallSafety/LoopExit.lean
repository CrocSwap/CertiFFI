/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopJoin

/-! Leave a loop at the first element where a data test holds, or after the
last element. The values are plain list functions. The machine theorems below
connect them to recorded paths and give the exact number of steps. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Exit
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std Loop
set_option autoImplicit false

section Values
variable {α α' β : Type}

/-- The value `found` at the first element where `hit` holds, else `last`. -/
def first (hit : α → Bool) (found : α → β) (last : β) : List α → β
  | [] => last
  | x :: xs => if hit x then found x else first hit found last xs

/-- Two arrays read side by side. -/
def first2 (hit : α → α' → Bool) (found : α → α' → β) (last : β) : List α → List α' → β
  | x :: xs, y :: ys => if hit x y then found x y else first2 hit found last xs ys
  | _, _ => last

/-- The same choice through the first index. `found` may use the index. -/
def outcome (hit : α → Bool) (found : Nat → α → β) (last : β) (xs : List α) : β :=
  if h : xs.findIdx hit < xs.length then found (xs.findIdx hit) xs[xs.findIdx hit] else last

theorem outcome_hit {hit : α → Bool} {found : Nat → α → β} {last : β} {xs : List α}
    (h : xs.findIdx hit < xs.length) :
    outcome hit found last xs = found (xs.findIdx hit) xs[xs.findIdx hit] := by
  rw [outcome, dite_eq_left h]

theorem outcome_miss {hit : α → Bool} {found : Nat → α → β} {last : β} {xs : List α}
    (h : ¬ xs.findIdx hit < xs.length) : outcome hit found last xs = last := by
  rw [outcome, dite_eq_right h]

theorem outcome_first (hit : α → Bool) (found : α → β) (last : β) (xs : List α) :
    outcome hit (fun _ x => found x) last xs = first hit found last xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [first, ← ih]
    cases h : hit x <;> simp [outcome, List.findIdx_cons, h]

theorem outcome_first2 (hit : α → α' → Bool) (found : α → α' → β) (last : β)
    (xs : List α) (ys : List α') :
    outcome (fun p => hit p.1 p.2) (fun _ p => found p.1 p.2) last (xs.zip ys) =
      first2 hit found last xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [first2, ← ih]
      cases h : hit x y <;> simp [outcome, List.zip_cons_cons, List.findIdx_cons, h]

/-- An index result does not look at the element. -/
theorem outcome_index (hit : α → Bool) (found : Nat → β) (last : β) (xs : List α) {n : Nat}
    (len : xs.length = n) : outcome hit (fun i _ => found i) last xs =
      if xs.findIdx hit < n then found (xs.findIdx hit) else last := by
  subst n
  unfold outcome
  split <;> rfl

/-- If the final value is the index function at the length, no case split remains. -/
theorem outcome_position (hit : α → Bool) (found : Nat → β) (xs : List α) {n : Nat}
    (len : xs.length = n) :
    outcome hit (fun i _ => found i) (found n) xs = found (xs.findIdx hit) := by
  subst n
  rw [outcome_index _ _ _ _ rfl]
  split
  · rfl
  · have := List.findIdx_le_length (xs := xs) (p := hit)
    rw [show xs.findIdx hit = xs.length by omega]

theorem outcome_search (hit : α → Bool) (xs : List α) :
    outcome hit (fun i _ => some i) none xs = xs.findIdx? hit := by
  rw [outcome_index _ _ _ _ rfl, List.findIdx?_eq_guard_findIdx_lt, Option.guard]
  simp only [decide_eq_true_eq]

/-- Compare two list functions one element at a time. -/
theorem induct {f g : List α → β} (nil : f [] = g [])
    (cons : ∀ x xs, f xs = g xs → f (x :: xs) = g (x :: xs)) (xs : List α) : f xs = g xs := by
  induction xs with
  | nil => exact nil
  | cons x xs ih => exact cons x xs ih

theorem induct2 {f g : List α → List α' → β} (nil : f [] [] = g [] [])
    (cons : ∀ x y xs ys, xs.length = ys.length → f xs ys = g xs ys →
      f (x :: xs) (y :: ys) = g (x :: xs) (y :: ys))
    (xs : List α) (ys : List α') (same : xs.length = ys.length) : f xs ys = g xs ys := by
  induction xs generalizing ys with
  | nil => rw [List.length_eq_zero_iff.mp same.symm]; exact nil
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      have rest : xs.length = ys.length := Nat.succ.inj same
      exact cons x y xs ys rest (ih ys rest)

end Values

/-- The count is tested after each element. `j` is the first hit, or `n` if there is none. -/
def steps (skip enter back onHit exhausted n j : Nat) : Nat :=
  if n = 0 then skip else enter + min j (n-1) * back + if j < n then onHit else exhausted

/-- The count is tested before each element, so the last visit reads nothing. -/
def headSteps (enter back onHit exhausted n j : Nat) : Nat :=
  enter + j * back + if j < n then onHit else exhausted

variable {α β : Type} {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc head : BitVec 64} {pre : State → Prop}
  {skipCost enterCost backCost hitCost lastCost : Nat}

/-- Repeat the back edge a fixed number of times. -/
theorem reach (atHead : Nat → State → Prop) (m : Nat)
    (enter : RecordedContractN plan E scope enterCost pc head pre (atHead 0))
    (back : ∀ i, i < m →
      RecordedContractN plan E scope backCost head head (atHead i) (atHead (i+1))) :
    RecordedContractN plan E scope (enterCost + m * backCost) pc head pre (atHead m) := by
  induction m with
  | zero => simpa using enter
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (ih fun i hi => back i (by omega)).seq (back m (by omega))

/-- Every completed visit failed the test. -/
theorem earlier {hit : α → Bool} {xs : List α} {i : Nat} (hi : i < xs.findIdx hit)
    (lt : i < xs.length) : hit xs[i] = false := by
  simpa using List.not_of_lt_findIdx hi

theorem guarded (xs : List α) (hit : α → Bool) (found : Nat → α → β) (last : β)
    (atHead : Nat → State → Prop) (post : β → State → Prop)
    (skip : xs.length = 0 → ReturnedN plan E scope skipCost pc pre (post last))
    (enter : 0 < xs.length → RecordedContractN plan E scope enterCost pc head pre (atHead 0))
    (back : ∀ i, ∀ hi : i + 1 < xs.length, hit (xs[i]'(by omega)) = false →
      RecordedContractN plan E scope backCost head head (atHead i) (atHead (i+1)))
    (stop : ∀ i, ∀ hi : i < xs.length, hit xs[i] = true →
      ReturnedN plan E scope hitCost head (atHead i) (post (found i xs[i])))
    (exhausted : ∀ i, ∀ hi : i + 1 = xs.length, hit (xs[i]'(by omega)) = false →
      ReturnedN plan E scope lastCost head (atHead i) (post last)) :
    ReturnedN plan E scope
      (steps skipCost enterCost backCost hitCost lastCost xs.length (xs.findIdx hit))
      pc pre (post (outcome hit found last xs)) := by
  unfold steps
  by_cases empty : xs.length = 0
  · rw [ite_eq_left empty, outcome_miss (by omega)]
    exact skip empty
  · rw [ite_eq_right empty]
    by_cases h : xs.findIdx hit < xs.length
    · rw [ite_eq_left h, outcome_hit h, Nat.min_eq_left (by omega)]
      refine returnAfter (reach atHead _ (enter (by omega)) fun i hi => ?_)
        (stop _ h List.findIdx_getElem)
      exact back i (by omega) (earlier hi (by omega))
    · rw [ite_eq_right h, outcome_miss h, Nat.min_eq_right (by omega)]
      refine returnAfter (reach atHead _ (enter (by omega)) fun i hi => ?_)
        (exhausted (xs.length - 1) (by omega) (earlier (by omega) (by omega)))
      exact back i (by omega) (earlier (by omega) (by omega))

theorem headed (xs : List α) (hit : α → Bool) (found : Nat → α → β) (last : β)
    (atHead : Nat → State → Prop) (post : β → State → Prop)
    (enter : RecordedContractN plan E scope enterCost pc head pre (atHead 0))
    (back : ∀ i, ∀ hi : i < xs.length, hit xs[i] = false →
      RecordedContractN plan E scope backCost head head (atHead i) (atHead (i+1)))
    (stop : ∀ i, ∀ hi : i < xs.length, hit xs[i] = true →
      ReturnedN plan E scope hitCost head (atHead i) (post (found i xs[i])))
    (exhausted : ReturnedN plan E scope lastCost head (atHead xs.length) (post last)) :
    ReturnedN plan E scope
      (headSteps enterCost backCost hitCost lastCost xs.length (xs.findIdx hit))
      pc pre (post (outcome hit found last xs)) := by
  have le := List.findIdx_le_length (xs := xs) (p := hit)
  have walked := reach atHead (xs.findIdx hit) enter fun i hi =>
    back i (by omega) (earlier hi (by omega))
  unfold headSteps
  by_cases h : xs.findIdx hit < xs.length
  · rw [ite_eq_left h, outcome_hit h]
    exact returnAfter walked (stop _ h List.findIdx_getElem)
  · rw [ite_eq_right h, outcome_miss h]
    rw [show xs.findIdx hit = xs.length by omega] at walked ⊢
    exact returnAfter walked exhausted

end CertiFFI.Card.Entry.CallSafety.Exit
end
