/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.FunctionalAdapter
public import CertiFFI.Card.Entry.RecordedSnapshotCall

/-! Attach a functional body on the caller's snapshot anchor to the very
execution recorded from BL through RET. The child walk supplies LR. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open KitMem OSWitness.Linux OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

structure SnapshotReturn (plan : AccessPlan) (E : Env) (P : VA → Prop)
    (pc next entry stop : VA) (parent : State) (t : StateSnap) : Prop where
  run : ∀ {Q R : State → Prop},
    Contract (stopAt E next) entry stop (atSnap parent (linked pc t)) Q →
    (∀ u v, Q u → RetPost u v retX30Fields → Run E 1 u v → R v) →
    RecordedContract plan E P pc next (atSnap parent t) R

namespace SnapshotReturn
variable {plan : AccessPlan} {E : Env} {P : VA → Prop}
  {pc next entry stop : VA} {parent : State} {t : StateSnap}

theorem ofWalk {w : BitVec 32} {imm : BitVec 26} {d a : Nat}
    (k : LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (bl : BlSite E pc entry w imm) (row : plan pc = some (.bl imm,d))
    (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (resume : pc + 4#64 = next) (ret : RetSite E stop next)
    (last : plan stop = some (.ret retX30Fields,a))
    (first : entry ≠ next) (exit : stop ≠ next)
    (walk : ∀ v, At E entry v → atSnap parent (linked pc t) v →
      RecordedContract (omitPC plan stop) E P entry stop (fun x => x = v)
        (fun y => y.regs.gpr[30] = next)) :
    SnapshotReturn plan E P pc next entry stop parent t := by
  subst next
  constructor
  intro Q R body post u cur h
  obtain ⟨v,jump,atV,bp,log⟩ := Recorded.stepBl (P := P) good det bl cur row plain
  have snap : atSnap parent (linked pc t) v := by
    refine ⟨h.1.trans jump.walk,?_,bp.sp.trans h.2.2.1,trivial,?_⟩
    · rw [bp.gpr,h.2.1,cur.1]
      apply Vector.ext
      intro i hi
      simp [linked,Vector.setIfInBounds,Array.setIfInBounds]
      <;> rfl
    · intro q hq
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,bp.frame q]
      exact h.2.2.2.2 q hq
  have both := Attach.beforeRet (plan := plan) (attachContract body) k good det
    ret.mem first exit ret.low (walk v atV snap) (by rintro _ rfl; exact snap) (fun _ lr => lr)
  obtain ⟨n,b,r,atB,⟨lr,q⟩,trace⟩ := both v atV rfl
  obtain ⟨c,step,atC,rp,tail⟩ := Recorded.stepRet (P := P) good det ret atB lr last
  exact ⟨1+n+1,c,(jump.append r).append step,atC,post b c q rp step,(log.append trace).append tail⟩

theorem state {g : Vector VA 31} {sp : VA} {fl : Option (BitVec 4)} {V : Walk.Bytes}
    (j : SnapshotReturn plan E P pc next entry stop parent t)
    (body : Contract (stopAt E next) entry stop (atSnap parent (linked pc t))
      (atState parent g sp fl V)) :
    RecordedContract plan E P pc next (atSnap parent t) (atState parent g sp none V) := by
  refine j.run body ?_
  intro u v h rp step
  refine ⟨h.1.trans step.walk,rp.gpr.trans h.2.1,rp.sp.trans h.2.2.1,trivial,?_⟩
  intro q hq
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,rp.frame q]
  exact h.2.2.2.2 q hq

theorem project {A B : StateSnap → Prop}
    (j : SnapshotReturn plan E P pc next entry stop parent t)
    (body : Contract (stopAt E next) entry stop (atSnap parent (linked pc t)) (holds parent A))
    (post : ∀ u, A u → B {u with fl := none}) :
    RecordedContract plan E P pc next (atSnap parent t) (holds parent B) := by
  refine j.run body ?_
  rintro u v ⟨x,p,h⟩ rp step
  refine ⟨_,post x p,h.1.trans step.walk,rp.gpr.trans h.2.1,rp.sp.trans h.2.2.1,trivial,?_⟩
  intro q hq
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,rp.frame q]
  exact h.2.2.2.2 q hq

end SnapshotReturn
end CertiFFI.Card.Entry
end
