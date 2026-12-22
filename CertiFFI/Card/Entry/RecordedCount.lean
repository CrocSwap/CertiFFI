/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedContract

/-! Preserve both the public step count and the access record through a loop. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

def RecordedContractN (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop)
    (n : Nat) (pc next : BitVec 64) (P Q : State → Prop) : Prop :=
  ∀ s, At E pc s → P s → ∃ t, Run E n s t ∧ At E next t ∧ Q t ∧ Recorded plan E scope n s t

namespace RecordedContractN
variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc mid next : BitVec 64} {P M Q : State → Prop} {n m : Nat}

theorem forget (h : RecordedContractN plan E scope n pc next P Q) :
    RecordedContract plan E scope pc next P Q :=
  fun s start pre => ⟨n,h s start pre⟩

theorem seq (left : RecordedContractN plan E scope n pc mid P M)
    (right : RecordedContractN plan E scope m mid next M Q) :
    RecordedContractN plan E scope (n+m) pc next P Q := by
  intro s start pre
  obtain ⟨u,first,atU,h,log⟩ := left s start pre
  obtain ⟨t,last,atT,out,tailLog⟩ := right u atU h
  exact ⟨t,first.append last,atT,out,log.append tailLog⟩

/-- Index k means k+1 iterations remain, including the final fall-through. -/
theorem dowhile (inv : Nat → State → Prop) (k D : Nat)
    (back : ∀ i < k, RecordedContractN plan E scope D pc pc (inv (i+1)) (inv i))
    (last : RecordedContractN plan E scope D pc next (inv 0) Q) :
    RecordedContractN plan E scope ((k+1)*D) pc next (inv k) Q := by
  induction k with
  | zero => simpa using last
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (back k (Nat.lt_succ_self _)).seq (ih fun i hi => back i (Nat.lt_succ_of_lt hi))

/-- The bypass owes no invariant and executes no loop body. The entering arm
carries the complete state predicate at every back edge. -/
theorem guarded {skipCost entryCost : Nat} (inv : Nat → State → Prop) (N D : Nat)
    (skip : N = 0 → RecordedContractN plan E scope skipCost pc next P Q)
    (init : N ≠ 0 → RecordedContractN plan E scope entryCost pc mid P (inv (N-1)))
    (back : ∀ k, k+1 < N → RecordedContractN plan E scope D mid mid (inv (k+1)) (inv k))
    (last : N ≠ 0 → RecordedContractN plan E scope D mid next (inv 0) Q) :
    RecordedContractN plan E scope (if N = 0 then skipCost else entryCost + N*D) pc next P Q := by
  cases N with
  | zero => exact skip rfl
  | succ n =>
    have pos := Nat.succ_ne_zero n
    rw [if_neg pos]
    exact (init pos).seq (dowhile inv n D (fun k hk => back k (Nat.succ_lt_succ hk)) (last pos))

end RecordedContractN
end CertiFFI.Card.Entry
end
