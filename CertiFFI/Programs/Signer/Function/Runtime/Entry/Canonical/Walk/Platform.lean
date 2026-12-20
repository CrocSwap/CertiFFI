/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.DirectReady
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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

/-- The instruction-independent part of a cycle start. This lets the
caller and the comparator use their own inventories at a call boundary. -/
structure Platform (s : State) : Prop where
  chip : ChipPremises (seeReset s)
  os : OsMaintainedPremises (seeReset s)
  run : S3RebuildStart.EntryRun (seeReset s)
  scope : CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : userP (seeReset s)

theorem platform_of_start {s f : State} {w : BitVec 32} {inv : InventoryWitnesses}
    {c : Translate.Cfg} {a : AccessDescriptor} (B : Start Rat inv s c a w f) :
    Platform s := by
  have hk := B.hK
  have hc := cfgCarry_of_hyp B.H
  exact ⟨⟨hk.ready.aa64el0, hk.ready.noAArch32Above, hk.ready.implementationParameters,
      hk.ready.securityEncoding, hk.ready.census, hc.intCfg, hc.nonSecure, hc.gcsEnRes0,
      hc.ls64Dep, hc.noMteStoreOnly, hc.mte4PAuth2, ⟨hc.esm, hc.pien⟩⟩,
    ⟨hk.ready.cfg.software, hk.ready.cfg.debugOff, hk.ready.cfg.catchQuiet,
      hk.ready.cfg.cycleReady, hc.syncCfg, B.H.memCfg, hc.pmuUserOff,
      B.H.noStep, B.H.hdataBacked⟩,
    ⟨hk.ready.el0, hk.ready.aarch64, hk.ready.seeClean, hk.ready.noTx, B.H.hnoReset,
      B.H.hnoIllegal⟩, hk.scope, hk.emuOff, B.hP⟩

theorem Platform.ready {s : State} {pc : BitVec 64} {w : BitVec 32}
    (h : Platform s) (atPC : s.regs._PC = pc) (q : QuietPend s.regs)
    (bn : Register.BTypeNext.get (seeReset s).regs = 0#2)
    (ls : featureAt (seeReset s).regs .FEAT_LS64 = false)
    (ft : FetchAt s pc w)
    (cfg : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
      InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56) :
    Ready s pc w ∧ Small s := by
  obtain ⟨img,hi,eq⟩ := ft.image
  have code := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at code
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls,l,i,e,k,retry,_,_⟩ := st
  have p : (seeReset s).regs._PC = pc := atPC
  have N : NextWordFacts fullInventory (seeReset s) (img 0) (img 1) (img 2) (img 3) :=
    ⟨cfg, by rw [p]; exact ft.aligned, by rw [p]; exact code, cls,l,i,e,k,retry⟩
  refine ⟨⟨atPC,h.run.el0,q,bn,ft.aligned,⟨_,_,_,_,eq,code⟩,
    fun j hj => hi.backed hj,?_⟩,?_⟩
  · rw [← eq]
    exact S3RebuildStart.start_of_entry h.chip h.os h.run h.scope h.emu h.user N
      (by simp [ls]) (fun _ _ hw => hw)
  · obtain ⟨c,_,_,scope,small⟩ := cfg
    intro d hd
    change cfgAt (seeReset s) (seeReset s).regs._PC = some d at hd
    rw [scope.cfg] at hd
    cases hd
    exact small

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
