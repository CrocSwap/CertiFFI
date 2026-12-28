/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedJoin
public import CertiFFI.Card.Walk.SnapshotCall

/-! Charge the call once and retain the incoming byte view and original anchor. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.RecordedContract
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open KitMem OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem snapshotCallExact {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {s₀ : State} {t : StateSnap} {pc target : VA} {w : BitVec 32} {imm : BitVec 26}
    {d : Nat} {A : StateSnap → Prop}
    (good : E.Safe) (det : CodeDet E.code) (site : BlSite E pc target w imm)
    (placed : plan pc = some (.bl imm,d)) (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (body : ∀ u v, At E pc u → atSnap s₀ t u → BlPost u v imm → Run E 1 u v →
      At E target v → atSnap s₀ (linked pc t) v →
      RecordedContract plan E scope target (pc + 4#64) (fun x => x = v) (holds s₀ A)) :
    RecordedContract plan E scope pc (pc + 4#64) (atSnap s₀ t) (holds s₀ A) := by
  have enter : ∀ u v, At E pc u → atSnap s₀ t u → BlPost u v imm → Run E 1 u v →
      At E target v → atSnap s₀ (linked pc t) v := by
    intro u v start h bp step _
    refine ⟨h.1.trans step.walk,?_,bp.sp.trans h.2.2.1,trivial,?_⟩
    · rw [bp.gpr,h.2.1,start.1]
      apply Vector.ext
      intro i hi
      simp [linked,Vector.setIfInBounds,Array.setIfInBounds]
      <;> rfl
    · intro q hq
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,bp.frame q]
      exact h.2.2.2.2 q hq
  exact call (childPre := fun _ v x => x = v)
    (childPost := fun _ _ => holds s₀ A) good det site placed plain (fun _ _ _ _ _ _ _ => rfl)
    (fun u v st h bp run atV => body u v st h bp run atV (enter u v st h bp run atV))
    (fun _ _ _ _ _ _ _ _ _ _ _ h => h)

theorem snapshotCallAt {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {s₀ : State} {t : StateSnap} {pc target : VA} {w : BitVec 32} {imm : BitVec 26}
    {d : Nat} {A : StateSnap → Prop}
    (good : E.Safe) (det : CodeDet E.code) (site : BlSite E pc target w imm)
    (placed : plan pc = some (.bl imm,d)) (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (body : ∀ u v, At E pc u → atSnap s₀ t u → BlPost u v imm → Run E 1 u v →
      At E target v → atSnap s₀ (linked pc t) v →
      RecordedContract plan E scope target (pc + 4#64) (atSnap s₀ (linked pc t)) (holds s₀ A)) :
    RecordedContract plan E scope pc (pc + 4#64) (atSnap s₀ t) (holds s₀ A) := by
  refine snapshotCallExact good det site placed plain ?_
  intro u v st h bp step atV snap
  exact conseq (by rintro _ rfl; exact snap) (body u v st h bp step atV snap) (fun _ p => p)

theorem snapshotCall {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {s₀ : State} {t : StateSnap} {pc target : VA} {w : BitVec 32} {imm : BitVec 26}
    {d : Nat} {A : StateSnap → Prop}
    (good : E.Safe) (det : CodeDet E.code) (site : BlSite E pc target w imm)
    (placed : plan pc = some (.bl imm,d)) (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (body : RecordedContract plan E scope target (pc + 4#64)
      (atSnap s₀ (linked pc t)) (holds s₀ A)) :
    RecordedContract plan E scope pc (pc + 4#64) (atSnap s₀ t) (holds s₀ A) := by
  exact snapshotCallAt good det site placed plain (fun _ _ _ _ _ _ _ _ => body)

end CertiFFI.Card.Entry.RecordedContract
end
