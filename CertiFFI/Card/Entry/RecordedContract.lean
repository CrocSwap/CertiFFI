/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLift
public import CertiFFI.Card.Walk.Snapshot

/-! Execution contracts whose witnesses also retain the counted access record.
The functional projection keeps the same states, count and postcondition. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

def RecordedContract (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop)
    (pc next : BitVec 64) (P Q : State → Prop) : Prop :=
  ∀ s, At E pc s → P s → ∃ n t, Run E n s t ∧ At E next t ∧ Q t ∧ Recorded plan E scope n s t

namespace RecordedContract
variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc mid next : BitVec 64} {P P' M Q Q' : State → Prop}

theorem toContract (c : RecordedContract plan E scope pc next P Q) :
    Contract E pc next P Q := by
  intro s start h
  obtain ⟨n,t,run,exit,post,_⟩ := c s start h
  exact ⟨n,t,run,exit,post⟩

/-- Embed a local contract into a larger plan while preserving each reached
lookup, the execution length and the functional result. -/
theorem extend {localPlan : AccessPlan} (c : RecordedContract localPlan E scope pc next P Q)
    (placed : ∀ addr row, localPlan addr = some row → plan addr = some row) :
    RecordedContract plan E scope pc next P Q := by
  intro s start h
  obtain ⟨n,t,run,exit,post,log⟩ := c s start h
  exact ⟨n,t,run,exit,post,log.extend placed⟩

theorem refl (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (pc : BitVec 64)
    (P : State → Prop) : RecordedContract plan E scope pc pc P P := by
  intro s start h
  exact ⟨0,s,Run.refl E s,start,h,SysRun.refl E s,fun _ k =>
    ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩

theorem conseq (pre : ∀ s, P' s → P s) (c : RecordedContract plan E scope pc next P Q)
    (post : ∀ t, Q t → Q' t) : RecordedContract plan E scope pc next P' Q' := by
  intro s start h
  obtain ⟨n,t,run,exit,out,log⟩ := c s start (pre s h)
  exact ⟨n,t,run,exit,post t out,log⟩

theorem seq (left : RecordedContract plan E scope pc mid P M)
    (right : RecordedContract plan E scope mid next M Q) :
    RecordedContract plan E scope pc next P Q := by
  intro s start h
  obtain ⟨n,u,ru,atU,hu,x⟩ := left s start h
  obtain ⟨m,t,rt,exit,out,y⟩ := right u atU hu
  exact ⟨n+m,t,ru.append rt,exit,out,x.append y⟩

variable {s₀ : State} {A : StateSnap → Prop}

theorem fromHolds (step : ∀ v, A v →
    RecordedContract plan E scope pc next (atSnap s₀ v) Q) :
    RecordedContract plan E scope pc next (holds s₀ A) Q := by
  rintro s start ⟨v,h,snap⟩
  exact step v h s start snap

theorem establish {v : StateSnap}
    (edge : RecordedContract plan E scope pc next P (atSnap s₀ v)) (post : A v) :
    RecordedContract plan E scope pc next P (holds s₀ A) :=
  conseq (fun _ h => h) edge (fun _ h => ⟨v,post,h⟩)

end RecordedContract
end CertiFFI.Card.Entry
end
