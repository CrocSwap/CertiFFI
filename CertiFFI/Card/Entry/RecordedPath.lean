/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedJoin

/-! The path occupies the execution field of an ordinary contract. This lets
direct proofs retain their tuple patterns and compose records with append. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

/-- Keep the ordinary run, including DIT and SSBS preservation, beside its log. -/
structure RecordedRun (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop)
    (n : Nat) (s t : State) : Prop where
  run : Run E n s t
  log : Recorded plan E scope n s t

theorem RecordedRun.append {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {n m : Nat} {s t u : State} (a : RecordedRun plan E scope n s t)
    (b : RecordedRun plan E scope m t u) : RecordedRun plan E scope (n + m) s u :=
  ⟨a.run.append b.run,a.log.append b.log⟩

def RecordedPath (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop)
    (pc next : BitVec 64) (P Q : State → Prop) : Prop :=
  ∀ s, At E pc s → P s → ∃ n t, RecordedRun plan E scope n s t ∧ At E next t ∧ Q t

namespace RecordedPath
variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc next : BitVec 64} {P Q A B : State → Prop}

theorem ofContract (c : RecordedContract plan E scope pc next P Q) :
    RecordedPath plan E scope pc next P Q := by
  intro s start h
  obtain ⟨n,t,run,exit,post,log⟩ := c s start h
  exact ⟨n,t,⟨run,log⟩,exit,post⟩

theorem contract (c : RecordedPath plan E scope pc next P Q) :
    RecordedContract plan E scope pc next P Q := by
  intro s start h
  obtain ⟨n,t,log,exit,post⟩ := c s start h
  exact ⟨n,t,log.run,exit,post,log.log⟩

theorem conseq (pre : ∀ s, A s → P s) (c : RecordedPath plan E scope pc next P Q)
    (post : ∀ t, Q t → B t) : RecordedPath plan E scope pc next A B :=
  ofContract (RecordedContract.conseq pre c.contract post)

variable {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
  {fl : Option (BitVec 4)} {V : Bytes} {w : BitVec 32} {align : Nat}
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem ret (good : E.Safe) (det : CodeDet E.code)
    (placed : plan pc = some (.ret retX30Fields,align))
    (mem : E.code pc retX30Word) (resume : E.code next w) (lr : g[30] = next) :
    RecordedPath plan E scope pc next (atState s₀ g sp fl V) (atState s₀ g sp none V) := by
  have low := good.low next w resume
  apply ofContract
  apply RecordedContract.ret good det ⟨mem,⟨w,resume⟩,by omega⟩ placed
  · intro s h
    rw [h.2.1,lr]
  · intro s t h rp last
    refine ⟨h.1.trans last.walk,rp.gpr.trans h.2.1,rp.sp.trans h.2.2.1,trivial,?_⟩
    intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,rp.frame q]
    exact h.2.2.2.2 q hq

/-- Bind a child only after the real BL, retaining the original walk anchor. -/
theorem call {target : BitVec 64} {imm : BitVec 26} {u : State}
    {D : State → Prop} {Q : State → State → Prop}
    (good : E.Safe) (det : CodeDet E.code) (site : BlSite E pc target w imm)
    (placed : plan pc = some (.bl imm,align)) (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (bind : ∀ v, At E pc u → BlPost u v imm → Run E 1 u v → D v)
    (child : ∀ v, atState s₀ (g.set 30 (pc + 4#64) (by decide)) sp none V v → D v →
      RecordedPath plan E scope target (pc + 4#64) (fun s => s = v) (Q v))
    (start : At E pc u) (h : atState s₀ g sp fl V u) :
    ∃ n t, RecordedRun plan E scope n u t ∧ At E (pc + 4#64) t ∧ ∃ v,
      atState s₀ (g.set 30 (pc + 4#64) (by decide)) sp none V v ∧
      Q v t ∧ Walks (seeReset s₀) (seeReset t) := by
  obtain ⟨v,step,atV,bp,bl⟩ := Recorded.stepBl (P := scope) good det site start placed plain
  have hv : atState s₀ (g.set 30 (pc + 4#64) (by decide)) sp none V v := by
    refine ⟨h.1.trans step.walk,?_,bp.sp.trans h.2.2.1,trivial,?_⟩
    · rw [bp.gpr,start.1,h.2.1]
    · intro q hq
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,bp.frame q]
      exact h.2.2.2.2 q hq
  obtain ⟨n,t,path,exit,post⟩ := child v hv (bind v start bp step) v atV rfl
  exact ⟨1+n,t,⟨step.append path.run,bl.append path.log⟩,exit,v,hv,post,hv.1.trans path.run.walk⟩

end RecordedPath
end CertiFFI.Card.Entry
end
