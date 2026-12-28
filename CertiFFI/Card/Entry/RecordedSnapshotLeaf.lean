/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.FunctionalAdapter
public import CertiFFI.Card.Entry.RecordedJoin

/-! Keep the reached walk origin when a leaf uses its entry as a local snapshot anchor. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.RecordedContract
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open OSWitness.Linux IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

theorem snapshotLeaf {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {parent s : State} {v u : StateSnap} {entry pc lr : BitVec 64} {w : BitVec 32}
    {align : Nat} {A : StateSnap → Prop} {R : State → Prop}
    (k : LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (placed : plan pc = some (.ret retX30Fields,align)) (mem : E.code pc retX30Word)
    (resume : E.code lr w) (low : lr.toNat < 2^55) (first : entry ≠ lr) (exit : pc ≠ lr)
    (snap : atSnap parent v s)
    (walk : RecordedContract (omitPC plan pc) E scope entry pc (fun x => x = s) R)
    (link : ∀ t, R t → t.regs.gpr[30] = lr)
    (body : Contract (stopAt E lr) entry pc (atSnap s v) (atSnap s u))
    (post : A u) (forget : ∀ z, A z → A {z with fl := none}) :
    RecordedContract plan E scope entry lr (fun x => x = s) (holds parent A) := by
  have both := Attach.beforeRet (plan := plan) (attachContract body) k good det mem first exit low
    walk (by rintro _ rfl; exact ⟨.refl _,snap.2⟩) link
  let Q := fun z : StateSnap => A z ∧ z.g[30] = lr
  have edge : RecordedContract plan E scope entry pc (fun x => x = s) (holds parent Q) := by
    rintro _ cur rfl
    obtain ⟨n,t,run,atT,⟨r,h⟩,log⟩ := both _ cur rfl
    have eq := link t r
    rw [h.2.1] at eq
    exact ⟨n,t,run,atT,⟨u,⟨post,eq⟩,snap.1.trans h.1,h.2⟩,log⟩
  refine conseq (fun _ h => h) (seq edge (returnThroughLR good det placed mem resume low
    (fun _ h => h.2) (fun z h => ⟨forget z h.1,h.2⟩))) ?_
  rintro _ ⟨z,h,atZ⟩
  exact ⟨z,h.1,atZ⟩

end CertiFFI.Card.Entry.RecordedContract
end
