/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Loop

/-! Compose recorded loop paths whose costs depend on the input and index.
An early exit charges only completed back edges and the selected terminal path. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc head done : BitVec 64} {pre : State → Prop} {skipCost enterCost : Nat}

/-- Sum the costs at indices strictly below the supplied bound. -/
def total (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => total d i + d i

theorem visitCost (inv : Nat → State → Prop) (n : Nat) (d : Nat → Nat)
    (enter : 0 < n → RecordedContractN plan E scope enterCost pc head pre (inv 0))
    (back : ∀ i, i + 1 < n →
      RecordedContractN plan E scope (d i) head head (inv i) (inv (i+1)))
    {i : Nat} (hi : i < n) :
    RecordedContractN plan E scope (enterCost + total d i) pc head pre (inv i) := by
  induction i with
  | zero => exact enter hi
  | succ i ih =>
    rw [total, ← Nat.add_assoc]
    exact (ih (by omega)).seq (back i hi)

theorem countedCost {post : State → Prop} (inv : Nat → State → Prop) (n : Nat) (d : Nat → Nat)
    (skip : n = 0 → RecordedContractN plan E scope skipCost pc done pre post)
    (enter : 0 < n → RecordedContractN plan E scope enterCost pc head pre (inv 0))
    (back : ∀ i, i + 1 < n →
      RecordedContractN plan E scope (d i) head head (inv i) (inv (i+1)))
    (exit : ∀ i, i + 1 = n →
      RecordedContractN plan E scope (d i) head done (inv i) post) :
    RecordedContractN plan E scope (if n = 0 then skipCost else enterCost + total d n)
      pc done pre post := by
  cases n with
  | zero => exact skip rfl
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), total, ← Nat.add_assoc]
    exact (visitCost inv (k+1) d enter back (Nat.lt_succ_self k)).seq (exit k rfl)

/-- The length itself denotes exhaustion, including the empty case. -/
def firstHit (hit : Nat → Bool) (n : Nat) := (List.range n).findIdx hit

theorem firstHit_le (hit : Nat → Bool) (n : Nat) : firstHit hit n ≤ n := by
  simpa only [firstHit, List.length_range] using
    (List.findIdx_le_length (xs := List.range n) (p := hit))

theorem firstHit_prior {hit : Nat → Bool} {n i : Nat} (h : i < firstHit hit n) :
    hit i = false := by
  unfold firstHit at h
  simpa only [List.getElem_range] using List.not_of_lt_findIdx h

theorem firstHit_found {hit : Nat → Bool} {n : Nat} (h : firstHit hit n < n) :
    hit (firstHit hit n) = true := by
  have lt : firstHit hit n < (List.range n).length := by simpa using h
  simpa only [List.getElem_range] using
    ((List.findIdx_eq (p := hit) lt).mp (show (List.range n).findIdx hit = firstHit hit n from rfl)).1

def exitCost (skipCost enterCost : Nat) (d onHit : Nat → Nat) (lastCost n k : Nat) :=
  if n = 0 then skipCost
  else if k < n then enterCost + total d k + onHit k
  else enterCost + total d (n-1) + lastCost

theorem earlyExitAt
    (inv : Nat → State → Prop) (post : Nat → State → Prop)
    (n : Nat) (hit : Nat → Bool) (d onHit : Nat → Nat) (lastCost : Nat)
    (k : Nat) (le : k ≤ n) (prior : ∀ i, i < k → hit i = false)
    (found : k < n → hit k = true)
    (skip : n = 0 → RecordedContractN plan E scope skipCost pc done pre (post n))
    (enter : 0 < n → RecordedContractN plan E scope enterCost pc head pre (inv 0))
    (back : ∀ i, i + 1 < n → hit i = false →
      RecordedContractN plan E scope (d i) head head (inv i) (inv (i+1)))
    (stop : ∀ i, i < n → hit i = true →
      RecordedContractN plan E scope (onHit i) head done (inv i) (post i))
    (last : ∀ i, i + 1 = n → hit i = false →
      RecordedContractN plan E scope lastCost head done (inv i) (post n)) :
    RecordedContractN plan E scope (exitCost skipCost enterCost d onHit lastCost n k)
      pc done pre (post k) := by
  have pathTo (i : Nat) (hi : i < n) (before : i ≤ k) :
      RecordedContractN plan E scope (enterCost + total d i) pc head pre (inv i) := by
    apply visitCost inv (i+1) d _ _ (Nat.lt_succ_self i)
    · exact fun _ => enter (by omega)
    · exact fun j hj => back j (by omega) (prior j (by omega))
  unfold exitCost
  split
  · rename_i empty
    rw [show k = n by omega]
    exact skip empty
  split
  · rename_i h
    exact (pathTo k h (Nat.le_refl k)).seq (stop k h (found h))
  · rw [show k = n by omega]
    exact (pathTo (n-1) (by omega) (by omega)).seq
      (last (n-1) (by omega) (prior (n-1) (by omega)))

theorem earlyExit
    (inv : Nat → State → Prop) (post : Nat → State → Prop)
    (n : Nat) (hit : Nat → Bool) (d onHit : Nat → Nat) (lastCost : Nat)
    (skip : n = 0 → RecordedContractN plan E scope skipCost pc done pre (post n))
    (enter : 0 < n → RecordedContractN plan E scope enterCost pc head pre (inv 0))
    (back : ∀ i, i + 1 < n → hit i = false →
      RecordedContractN plan E scope (d i) head head (inv i) (inv (i+1)))
    (stop : ∀ i, i < n → hit i = true →
      RecordedContractN plan E scope (onHit i) head done (inv i) (post i))
    (last : ∀ i, i + 1 = n → hit i = false →
      RecordedContractN plan E scope lastCost head done (inv i) (post n)) :
    RecordedContractN plan E scope
      (exitCost skipCost enterCost d onHit lastCost n (firstHit hit n))
      pc done pre (post (firstHit hit n)) :=
  earlyExitAt inv post n hit d onHit lastCost (firstHit hit n) (firstHit_le hit n)
    (fun _ h => firstHit_prior h) firstHit_found skip enter back stop last

end CertiFFI.Card.Entry.CallSafety.Loop
end
