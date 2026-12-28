/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CalleeFrame
public import CertiFFI.Card.Walk.OpStepSys

/-! Terminal RET for an external return address. Retain the full snapshot,
including the NZCV field, without requiring another fetch in the region. -/
open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
open IsaWitness.Release.Export.Walk.Region (ownWrites_of_noWrite)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Region CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Sail ArmFull
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem terminalRet {E : Env} {pc : BitVec 64} {s₀ : State} {v : StateSnap}
    (good : E.Safe) (det : CodeDet E.code) (mem : E.code pc retX30Word)
    (low : v.g[30].toNat < 2 ^ 55) :
    ∀ s, At E pc s → atSnap s₀ v s →
      ∃ t, Run E 1 s t ∧ t.regs._PC = v.g[30] ∧ atSnap s₀ v t := by
  rintro s ⟨atPC,w,code,cur⟩ h
  have eq := det pc w retX30Word code mem
  subst w
  have av : FormAvoidsOkPL @IsaWitness.Release.Export.CycleKeepsUserSplitPT.scallPT IsaWitness.Release.Export.CycleKeepsUserSplitPL.userPcall
      IsaWitness.Release.Export.FormInventory.fullInventory rebuildAvoid retX30Word := by
    have chk : wordRetAvoidsOk retX30Word = true := by decide +kernel
    simp only [wordRetAvoidsOk,Bool.and_eq_true] at chk
    have sub : ∀ l ∈ rebuildAvoid, l ∈ rebuildAvoid ++ fpLocs ++ btLocs := by
      intro l hl
      exact List.mem_append_left _ (List.mem_append_left _ hl)
    exact ChecksFor.avoids ⟨chk.1,chk.2⟩ rfl sub
  have guard : RetGuard s retX30Word retX30Fields :=
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,av,cur.bt,cur.sep,rfl,
      by rw [h.2.1]; exact low⟩
  obtain ⟨t,_,_,r⟩ := ret cur.ready guard
  obtain ⟨_,_,_,B⟩ := cur.ready.start
  obtain ⟨_,h₁,h₂⟩ := Step.cycle_hops B av r.cycle
  have run := Run.ofStep good mem atPC cur r.cycle (.snoc (.snoc (.refl _) h₁) h₂)
    (next_agree B av r.cycle) r.extra r.vec (ownWrites_of_noWrite (fun q _ => r.frame q))
    (fun _ => retClear cur.ready guard (by decide +kernel) r.cycle)
  refine ⟨t,run,by rw [r.pc,h.2.1],h.1.trans run.walk,r.gpr.trans h.2.1,r.sp.trans h.2.2.1,
    flagsMatch_of_eq h.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2,?_⟩
  intro q hq
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,r.frame]
  exact h.2.2.2.2 q hq

end CertiFFI.Card.Walk.OpStep
end
