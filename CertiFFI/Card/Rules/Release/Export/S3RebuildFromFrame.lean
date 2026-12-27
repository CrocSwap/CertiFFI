/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.InstructionBytes
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
/-! Rebuild using a frame proved for the executed instruction. Useful when a whole
call kind admits effects that the particular encoding excludes. -/
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Assumptions.L1CycleStartPremises357S (chip osMaintained runState word)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset keepLocs)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP userP_det)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Execution.Memory.Translation.Scope357
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.NextWordFacts
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open CertiFFI.Card.Rules.Release.Export.WordRunOfCode
open CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357
namespace CertiFFI.Card.Rules.Release.Export.S3RebuildFromFrame
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.CodeFetchView
set_option autoImplicit false

theorem kept {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start real inv s c acc w sF)
    (hraw : Agree rebuildLocs (seeReset s).regs t.regs) (hcyc : UserCycle real inv s t) :
    CycleReadyKept (seeReset t) ∧ userP (seeReset t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  have hc : Agree keepLocs (seeReset s).regs t.regs :=
    agree_sub keepLocs_sub hraw
  exact ⟨keeps_of_agree B.H B.hcs B.hWR B.hRS B.hK hcyc hc,
    userP_det _ _ (agree_comp hc (agree_seeReset (by decide) t)) B.hP⟩

theorem rebuild {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    {b0 b1 b2 b3 : BitVec 8}
    (B : Start real inv s c acc w sF)
    (hraw : Agree rebuildLocs (seeReset s).regs t.regs)
    (hcyc : UserCycle real inv s t) (hdb : DataMemoryBacked (seeReset t))
    (N : NextWordFacts inv (seeReset t) b0 b1 b2 b3) :
    ∃ (c' : Translate.Cfg) (acc' : AccessDescriptor) (sF' : State),
      Start real inv t c' acc' (codeWord b0 b1 b2 b3) sF' := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S3Fetch.facts
  have hAg := agree_comp hraw (agree_seeReset see_rebuildLocs t)
  have hC := cfgCarry_of_agree hAg (cfgCarry_of_hyp B.H)
  have hM : Mem.Store.MemPremises (seeReset t) :=
    ⟨hC.lse2, hC.noMTE2, noAlignCheck_of_agree hAg B.H.ready.el0
      B.H.ready.noAArch32Above ⟨0, B.H.hdataBacked.cfg 0⟩ B.H.memCfg.noAlignCheck⟩
  have ss := (pstate_SS_of_agree hAg).symm.trans B.H.noStep
  have il := (pstate_IL_of_agree hAg).symm.trans B.H.hnoIllegal
  obtain ⟨hK, hP⟩ := kept B hraw hcyc
  obtain ⟨c', acc', hacc, hIn, hoa⟩ := N.hcfg
  have hpa := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset t) hoa
  have eF := featureAt_of_agree hAg (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  obtain ⟨hW, -, tr, res⟩ := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := IsaWitness.Release.Export.FormInventory.fullInventory) hacc hIn hM N.hal hpa N.hcode
    N.hcls N.hldxp N.himp N.hesb N.h357
    (fun h => B.H.ls64Out (by rw [eF]; exact h)) B.H.invCanon
  obtain ⟨-, -, hrd⟩ := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.fetchRun_of_code hacc hIn hM
    N.hal hpa N.hcode
  have start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory inv
      (seeReset t) c' acc' :=
    { chip := ⟨hK.ready.aa64el0, hK.ready.noAArch32Above, hK.ready.implementationParameters,
        hK.ready.securityEncoding, hK.ready.census, hC.intCfg, hC.nonSecure, hC.gcsEnRes0,
        hC.ls64Dep, hC.noMteStoreOnly, hC.mte4PAuth2, ⟨hC.esm, hC.pien⟩⟩
      osMaintained := ⟨hK.ready.cfg.software, hK.ready.cfg.debugOff, hK.ready.cfg.catchQuiet,
        hK.ready.cfg.cycleReady, hC.syncCfg, hM, hC.pmuUserOff, ss, hdb⟩
      word := hW
      runState := ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.seeClean, hK.ready.noTx, hacc, tr,
        res, next_noReset B hcyc, il⟩ }
  have H' := OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have hword := word_of_startG start
  have hWR : WitnessedRetry inv (seeReset t) c' acc' := by
    intro alt halt pa a g p hok f0 f h0 hab
    rw [hrd alt halt pa a g p hok] at h0 hab
    exact N.hretry f0 f h0 hab
  have scope0 : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset t) :=
    ⟨hK.ready.el0, hK.ready.aarch64, il, N.hal,
      hK.ready.cfg.debugOff.mdscr.1, ⟨acc', c', hacc, hIn⟩⟩
  obtain ⟨sF', hrun⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (seeReset t) scope0 _ (CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code N.hcode)
  refine ⟨c', acc', sF', ?_⟩
  exact ⟨H', hK.scope, hWR,
    CertiFFI.Card.Execution.Memory.Translation.Scope357.runScope_of_word357S real inv _ H'.invCanon
      hword,
    CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357.retryScope_of_word357S real inv _ H'.invCanon
      hword, hrun, hK, hP⟩

end CertiFFI.Card.Rules.Release.Export.S3RebuildFromFrame
