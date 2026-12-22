/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.FormReplay
public import CertiFFI.Card.Walk.TimedPath
public import CertiFFI.Card.Entry.Retired

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Region
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Entry
set_option autoImplicit false

/-- Match both snapshots of a visit using the timed prefix through that cycle.
The earlier prefix also supplies the walk for access transport. -/
theorem recordTimed {n : Nat} {plan : AccessPlan} {P : VA → Prop} {E : Env} {a : State}
    {pc : Nat → BitVec 64} {inv : Nat → State → Prop} {word : Nat → BitVec 32}
    {op : Nat → Listing.Op} {align : Nat → Nat}
    (placed : ∀ j < n, plan (pc j) = some (op j,align j))
    (encoded : ∀ j < n, (op j).encode = word j)
    (det : CodeDet E.code) (code : ∀ j < n, E.code (pc j) (word j))
    (start : At E (pc 0) a) (init : inv 0 a)
    (pref : ∀ j, 0 < j → j ≤ n → Timed j E (pc 0) (pc j) (inv 0) (inv j))
    (positive : 0 < n)
    (row : ∀ j < n, ∀ p : RunStep, Run E j a p.pre → At E (pc j) p.pre →
      inv j p.pre → inv (j+1) p.post → E.code p.pre.regs._PC (op j).encode →
      Cursor E.code p.pre p.pre.regs._PC (op j).encode → Retired E P p (op j) (align j)) :
    ∃ t, Run E n a t ∧ At E (pc n) t ∧ inv n t ∧ Recorded plan E P n a t := by
  obtain ⟨t,_,run,exit,post⟩ := pref n positive (Nat.le_refl n) a start init
  refine ⟨t,run,exit,post,run.toSysRun,?_⟩
  intro main k
  obtain ⟨xs,_,_,whole,count,each⟩ := run.path main k
  refine ⟨_,_,_,whole,count,fun p hp => ⟨each p hp,?_⟩⟩
  obtain ⟨ys,ls,os,path,lt,edge⟩ := beforeVisit whole hp
  generalize len : ys.length = j at lt
  have hj : j < n := by omega
  obtain ⟨u,steps,_,_,after⟩ := pref (j+1) (by omega) hj a start init
  obtain ⟨_,back⟩ := pathPrefix path steps (by omega)
  rw [len,show j+1-j = 1 by omega] at back
  have eq : p.post = u := by
    cases back with
    | succ first rest =>
      cases rest
      injection edge.2.2.2.2.2.1.symm.trans first.1
  subst u
  have before : Run E j a p.pre ∧ At E (pc j) p.pre ∧ inv j p.pre := by
    cases Nat.eq_zero_or_pos j with
    | inl zero =>
      cases zero
      have nil := List.eq_nil_of_length_eq_zero len
      subst ys
      cases path
      exact ⟨Run.refl _ _,start,init⟩
    | inr pos =>
      obtain ⟨v,front,r,atV,view⟩ := pref j pos (by omega) a start init
      obtain ⟨_,last⟩ := pathPrefix path front (by omega)
      rw [len,Nat.sub_self] at last
      cases last
      exact ⟨r,atV,view⟩
  obtain ⟨reg,atPC,pre⟩ := before
  have pos := atPC.1
  refine ⟨reg.walk,op j,align j,by rw [pos]; exact placed j hj,row j hj p reg atPC pre after ?_ ?_⟩
  · rw [pos,encoded j hj]; exact code j hj
  · obtain ⟨_,w,mem,cur⟩ := atPC
    rw [pos,encoded j hj,← det _ w _ mem (code j hj)]
    exact cur

end CertiFFI.Card.Walk.Region
end
