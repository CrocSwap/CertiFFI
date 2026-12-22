/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.TimedRows

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std
set_option autoImplicit false

/-- For a segment of a larger plan, recover the exact operation and alignment
from the counted prefix. Other functions in the plan require no decoder facts. -/
theorem segment {n : Nat} {plan : AccessPlan} {E : Env} {P : VA → Prop} {a t : State}
    {pc : Nat → BitVec 64} {inv : Nat → State → Prop}
    {op : Nat → Listing.Op} {align : Nat → Nat}
    (log : Recorded plan E P n a t)
    (placed : ∀ j < n, plan (pc j) = some (op j,align j))
    (start : At E (pc 0) a) (init : inv 0 a)
    (pref : ∀ j, 0 < j → j ≤ n → Timed j E (pc 0) (pc j) (inv 0) (inv j))
    (main : Nat) (k : LinuxK) :
    ∃ xs ks os, PathOf (cycleEdge main) k a xs ks os k t ∧ xs.length = n ∧
      ∀ p ∈ xs, Within E p ∧ ∃ j < n, Retired E P p (op j) (align j) := by
  obtain ⟨xs,ks,os,path,len,each⟩ := log.visits main k
  refine ⟨xs,ks,os,path,len,?_⟩
  intro p hp
  obtain ⟨inside,_,w,b,atPlan,retired⟩ := each p hp
  obtain ⟨ys,ls,ps,front,lt,_⟩ := beforeVisit path hp
  generalize size : ys.length = j at lt
  have bound : j < n := by omega
  have pos : p.pre.regs._PC = pc j := by
    cases Nat.eq_zero_or_pos j with
    | inl zero =>
      cases zero
      have nil := List.eq_nil_of_length_eq_zero size
      subst ys
      cases front
      exact start.1
    | inr positive =>
      obtain ⟨u,steps,_,atPC,_⟩ := pref j positive (by omega) a start init
      obtain ⟨_,back⟩ := pathPrefix front steps (by omega)
      rw [size,Nat.sub_self] at back
      cases back
      exact atPC.1
  rw [pos,placed j bound] at atPlan
  cases atPlan
  exact ⟨inside,j,bound,retired⟩

end CertiFFI.Card.Entry.Recorded
end
