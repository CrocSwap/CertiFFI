/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SnapshotCall

/-! The BL view in Walk records writes and the link. Recover NZCV for
that very same cycle from the branch frame theorem. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open SvebM1b CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.Branch
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

theorem blFlags {E : Env} {pc target : BitVec 64} {s t : State}
    {w : BitVec 32} {imm : BitVec 26} {fl : Option (BitVec 4)}
    (det : CodeDet E.code) (row : CalleeFrame.BlSite E pc target w imm)
    (start : At E pc s) (post : BlPost s t imm) (flags : flagsMatch fl s) :
    flagsMatch fl t := by
  obtain ⟨_,w',mem,cur⟩ := start
  have eq := det pc w' w mem row.mem
  subst w'
  have r := cur.ready
  obtain ⟨c,a,f,B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site : LineCert.siteBl w (seeReset s) := by
    rintro m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr BL.form.seeIndex B.H hr cur.bt
    unfold btiFault at h ⊢
    rw [hy]
    exact h
  have cyc := post.cycle
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hk := KitBranch.bl_userV1_K I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (CanonDraws.canon_seeClean _ rfl) (CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el w (hfw_of_fetch B.hfetch) row.cf imm row.enc site hend
  exact flagsMatch_of_eq flags hk.1.2.2.1 hk.1.2.2.2.1 hk.1.2.2.2.2.1 hk.1.2.2.2.2.2.1

end CertiFFI.Card.Entry.CallSafety.Return
end
