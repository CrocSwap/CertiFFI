/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopCost

/-! Join paths ending at different RET sites. Each terminal arm supplies
the actual return step and its record, with no fetch at the caller. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

def ReturnedN (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop)
    (steps : Nat) (pc : BitVec 64) (pre post : State → Prop) : Prop :=
  ∀ s, At E pc s → pre s →
    ∃ dst, Run E steps s dst ∧ Recorded plan E scope steps s dst ∧
      dst.regs._PC = E.ret ∧ post dst

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc head : BitVec 64} {pre post : State → Prop} {skipCost enterCost : Nat}

theorem returnAfter {mid : State → Prop} {a b : Nat}
    (path : RecordedContractN plan E scope a pc head pre mid)
    (terminal : ReturnedN plan E scope b head mid post) :
    ReturnedN plan E scope (a+b) pc pre post := by
  intro s start h
  obtain ⟨u,r,cursor,m,log⟩ := path s start h
  obtain ⟨dst,t,tailLog,stop,out⟩ := terminal u cursor m
  exact ⟨dst,r.append t,log.append tailLog,stop,out⟩

/-- The final visit executes an exit path in place of a back edge. -/
def returnCost (skip enter : Nat) (d finalCost : Nat → Nat) : Nat → Nat
  | 0 => skip
  | i+1 => enter + total d i + finalCost i

theorem joinReturn (inv : Nat → State → Prop) (visits : Nat) (d finalCost : Nat → Nat)
    (skip : visits = 0 → ReturnedN plan E scope skipCost pc pre post)
    (enter : 0 < visits → RecordedContractN plan E scope enterCost pc head pre (inv 0))
    (back : ∀ i, i + 1 < visits →
      RecordedContractN plan E scope (d i) head head (inv i) (inv (i+1)))
    (exit : ∀ i, i + 1 = visits →
      ReturnedN plan E scope (finalCost i) head (inv i) post) :
    ReturnedN plan E scope (returnCost skipCost enterCost d finalCost visits) pc pre post := by
  cases visits with
  | zero => exact skip rfl
  | succ i =>
    exact returnAfter (visitCost inv (i+1) d enter back (Nat.lt_succ_self i)) (exit i rfl)

/-- Stop at the first successful test or after the last available element.
Each terminal cost includes its own return, including the empty case. -/
theorem joinFirst (inv postAt : Nat → State → Prop) (n : Nat) (hit : Nat → Bool)
    (d onHit exhausted : Nat → Nat)
    (skip : n = 0 → ReturnedN plan E scope skipCost pc pre (postAt n))
    (enter : 0 < n → RecordedContractN plan E scope enterCost pc head pre (inv 0))
    (back : ∀ i, i + 1 < n → hit i = false →
      RecordedContractN plan E scope (d i) head head (inv i) (inv (i+1)))
    (stop : ∀ i, i < n → hit i = true →
      ReturnedN plan E scope (onHit i) head (inv i) (postAt i))
    (last : ∀ i, i+1 = n → hit i = false →
      ReturnedN plan E scope (exhausted i) head (inv i) (postAt n)) :
    ReturnedN plan E scope (returnCost skipCost enterCost d
      (fun i => if hit i then onHit i else exhausted i)
      (min n (firstHit hit n + 1))) pc pre (postAt (firstHit hit n)) := by
  have le := firstHit_le hit n
  refine joinReturn (head := head) inv _ d _ ?_ ?_ ?_ ?_
  · intro empty
    rw [show firstHit hit n = n by omega]
    exact skip (by omega)
  · intro pos
    exact enter (by omega)
  · intro i before
    exact back i (by omega) (firstHit_prior (n := n) (by omega))
  · intro i done
    by_cases found : firstHit hit n < n
    · have eq : i = firstHit hit n := by omega
      subst i
      have test := firstHit_found found
      rw [ite_eq_left test]
      exact stop _ found test
    · have prior : hit i = false := firstHit_prior (n := n) (by omega)
      rw [ite_eq_right (by simp [prior]), show firstHit hit n = n by omega]
      exact last i (by omega) prior

end CertiFFI.Card.Entry.CallSafety.Loop
end
