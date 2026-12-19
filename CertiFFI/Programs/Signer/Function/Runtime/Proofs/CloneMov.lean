/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.CardW11
public import CertiFFI.Card.Rules.Release.Export.SvebStepHyps
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebNextCfg
public import CertiFFI.Card.Rules.Release.Export.SvebReachFrame
public import CertiFFI.Card.Rules.Release.Export.CanonDraws
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CloneStart
public import CertiFFI.Card.Rules.Release.Export.KitL1Step
public import CertiFFI.Card.Rules.Release.Export.KitL1Arm
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Clone
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance]
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance]
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

def mov : Forms.MoveWide.Fields := ⟨1, 0, 220, 8⟩

theorem encode_mov : Forms.MoveWide.Movz.data.encode mov = codeW 0 := by decide +kernel

theorem quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend stP.regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> decide +kernel

theorem movCycle (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ t, UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory stP t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, sF, B⟩ := start_stP real
  have hst := seeReset_stP
  have hw := mov_word
  have hpc := pc
  have H := B.H
  rw [hst] at H
  have hIn : InScope stP stP.regs._PC acc c := by cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF stP :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, by rw [hpc]; decide,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have hfw : fetchWord? stP stP.regs._PC = some (codeW 0) := by
    rw [← hw]; exact CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code code_stP
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hbt : stP.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
  have hok : FormRunOkAt real IsaWitness.Release.Export.FormInventory.fullInventory stP (codeW 0) :=
    CertiFFI.Card.Rules.Release.Export.CardRegArm.regArm
      (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
        (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl
      (fun _ _ h => h) _ Forms.MoveWide.Movz.data rfl stP (codeW 0)
      (by decide +kernel) _ _ [4658]
      (Forms.MoveWide.writeResult .MoveWideOp_Z mov)
      (Forms.MoveWide.footprint mov) mov encode_mov
      (SvebM1b.btiCases_shape _ _ _ mov _ _ _ (KitL1.moveWide_prog .MoveWideOp_Z mov rfl) real)
      (KitL1.moveWide_hWel .MoveWideOp_Z mov)
      (fun _ _ _ reach s' hs' => by
        have h := SvebM1b.site_bti hS4
          Forms.MoveWide.Movz.form.seeIndex H reach hbt
        unfold btiFault at h ⊢; rw [hs']; exact h)
      hS4 H
  have hq : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend (seeReset stP).regs := by
    rw [hst]; exact quiet
  rw [hst] at hq
  exact progress_of_code B.H B.hcs B.hWR B.hRS (by rw [hst]; exact hq) (codeW 0)
    (by rw [hst]; exact hfw) (by rw [hst]; exact sc) (by rw [hst]; exact hok)
    (by decide +kernel) (fun _ _ h => h)

theorem step {real : Type} [SailReal real] [SailReal.Laws real]
    {c : Cfg} {acc : AccessDescriptor} {sF t : State}
    (B : Start real fullInventory stP c acc (codeW 0) sF)
    (hcyc : UserCycle real fullInventory stP t) :
    t.regs._PC = stP.regs._PC + 4#64 ∧ t.regs.gpr[8] = 220#64 ∧
    ∃ m f dr, ReachExec (seeReset stP) f m dr (codeW 0) ∧ t.mem = m.mem := by
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hbt : (seeReset stP).regs.PSTATE.BTYPE = 0#2 := by decide +kernel
  have hf := SvebM1b.hfw_of_fetch B.hfetch
  obtain ⟨m, ⟨f, dr, reach⟩, _, hpc, hm, hg⟩ :=
    KitL1.regForm_user
      (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
        (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl hCL hS4
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (CanonDraws.canon_seeClean _ rfl)
      (CanonDraws.canon_drawsSafe _ rfl real) B.H hcyc el
      (codeW 0) hf _ Forms.MoveWide.Movz.data rfl (by decide +kernel)
      _ _ [4658] (Forms.MoveWide.writeResult .MoveWideOp_Z mov)
      (Forms.MoveWide.footprint mov) mov encode_mov
      (SvebM1b.btiCases_shape _ _ _ mov _ _ _ (KitL1.moveWide_prog .MoveWideOp_Z mov rfl) real)
      (fun _ ⟨_, _, hr⟩ y hy => by
        have h := SvebM1b.site_bti hS4 Forms.MoveWide.Movz.form.seeIndex B.H hr hbt
        unfold btiFault at h ⊢; rw [hy]; exact h)
      (KitL1.moveWide_hW .MoveWideOp_Z mov)
      8 (fun _ => 220#64) (fun m _ => by
        rw [KitL1.moveWide_hWg]
        have e : KitL1.moveWideG .MoveWideOp_Z mov m.regs.gpr = 220#64 := by
          change Forms.MoveWide.moveResult .MoveWideOp_Z 0#2 220#16 (0#64) = _
          decide +kernel
        rw [e]; rfl)
      (SvebM1b.hend_of B.H B.hcs B.hWR B.hRS hcyc.1)
  exact ⟨hpc, by rw [hg]; rfl, m, f, dr, reach, hm⟩

end CertiFFI.Programs.Signer.Runtime.Clone
end
