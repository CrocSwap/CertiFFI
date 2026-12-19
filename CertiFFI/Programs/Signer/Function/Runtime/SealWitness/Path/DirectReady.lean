/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Regions
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open S3Rebuild S3RebuildCfg.CfgCarry CycleKeepsUser CycleKeepsUserOk
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release IsaWitness.Release.Export IsaWitness.Std.Regime
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3RebuildMem
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-- Direct agreement is useful when the complete decoder admits other
system-register operations with effects outside this instruction's footprint. -/
theorem keptDirect {s t : State} {w : BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    {sf : State} (B : Start Rat fullInventory s c acc w sf)
    (cyc : UserCycle Rat fullInventory s t) (ag : Agree rebuildLocs (seeReset s).regs t.regs) :
    CycleReadyKept (seeReset t) ∧ userP (seeReset t) ∧
      Agree rebuildLocs (seeReset s).regs (seeReset t).regs := by
  have h : Agree cfgLocs (seeReset s).regs t.regs :=
    fun l hl => ag l (rLocs_sub _ (List.mem_append_left _ (List.mem_append_left _ hl)))
  exact ⟨keeps_of_agree B.H B.hcs B.hWR B.hRS B.hK cyc h,
    userP_det _ _ (agree_comp h (agree_seeReset (by decide) t)) B.hP,
    agree_comp ag (agree_seeReset see_rebuildLocs t)⟩

theorem hopsDirect {s t : State} {w : BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    {sf : State} (B : Start Rat fullInventory s c acc w sf)
    (cyc : UserCycle Rat fullInventory s t)
    (ag : Agree rebuildLocs (seeReset s).regs (seeReset t).regs) :
    ∃ x, Step.Hop (seeReset s) x ∧ Step.Hop x (seeReset t) ∧ DataMemoryBacked x := by
  obtain ⟨hrun, hout, hnoexc, _⟩ := cyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch x e b d cs hform _ hexec hmid hend _ =>
    obtain ⟨sF', drawn, reach⟩ := hexec
    have hW : ExecW x b := by
      rcases hmid with h | ⟨h, hel⟩
      · exact (instrOk_phases B.H B.hcs B.hWR B.hRS hrun reach hform h).1
      · exact (instrTaken_phases B.H B.hcs B.hWR B.hRS hrun reach hform h hel).1
    have h := reachFetchHyp B.H
    obtain ⟨ti, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr h reach
    exact ⟨x, ⟨ti, cfg⟩,
      ⟨takenInv_congr' hend.memPreserved hend.tagsPreserved hW.2.2.2.2.2,
        fun q => (cfgAt_of_agree ag q).trans (cfg q).symm⟩,
      (IsaWitness.Std.SveV1.sveFetchFrame h reach B.H.memCfg).2.1⟩

theorem restart {s t x : State} {w : BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    {sf : State} (B : Start Rat fullInventory s c acc w sf)
    (cyc : UserCycle Rat fullInventory s t)
    (ag : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (hk : CycleReadyKept (seeReset t)) (hu : userP (seeReset t))
    (h2 : Step.Hop x (seeReset t)) (db : DataMemoryBacked x)
    {b0 b1 b2 b3 : BitVec 8}
    (N : NextWordFacts fullInventory (seeReset t) b0 b1 b2 b3) :
    ∃ c' a' f', Start Rat fullInventory t c' a' (codeWord b0 b1 b2 b3) f' := by
  have le := littleEndian_of_agree ag
    ⟨B.H.ready.el0, B.H.ready.aarch64, B.H.ready.noAArch32Above, B.H.ready.aa64el0⟩
    ⟨hk.ready.el0, hk.ready.aarch64, hk.ready.noAArch32Above, hk.ready.aa64el0⟩
    B.H.hdataBacked.littleEndian
  have backed := dataBacked_of_taken db h2.2 h2.1 le
  have hc := cfgCarry_of_agree ag (cfgCarry_of_hyp B.H)
  have mem : Mem.Store.MemPremises (seeReset t) :=
    ⟨hc.lse2, hc.noMTE2, noAlignCheck_of_agree ag B.H.ready.el0 B.H.ready.noAArch32Above
      ⟨0, B.H.hdataBacked.cfg 0⟩ B.H.memCfg.noAlignCheck⟩
  have feat := featureAt_of_agree ag (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  exact S3RebuildStart.start_of_entry
    ⟨hk.ready.aa64el0, hk.ready.noAArch32Above, hk.ready.implementationParameters,
      hk.ready.securityEncoding, hk.ready.census, hc.intCfg, hc.nonSecure, hc.gcsEnRes0,
      hc.ls64Dep, hc.noMteStoreOnly, hc.mte4PAuth2, ⟨hc.esm, hc.pien⟩⟩
    ⟨hk.ready.cfg.software, hk.ready.cfg.debugOff, hk.ready.cfg.catchQuiet,
      hk.ready.cfg.cycleReady, hc.syncCfg, mem, hc.pmuUserOff,
      (pstate_SS_of_agree ag).symm.trans B.H.noStep, backed⟩
    ⟨hk.ready.el0, hk.ready.aarch64, hk.ready.seeClean, hk.ready.noTx, next_noReset B cyc,
      (pstate_IL_of_agree ag).symm.trans B.H.hnoIllegal⟩
    hk.scope hk.emuOff hu N (fun h => B.H.ls64Out (by rw [feat]; exact h)) B.H.invCanon

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
