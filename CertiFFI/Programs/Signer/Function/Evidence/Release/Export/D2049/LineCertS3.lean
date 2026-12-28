/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3Defs
public import CertiFFI.Card.Rules.Release.Export.LineCert.Init
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0View
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts
public import CertiFFI.Card.Rules.Release.Export.LineCert.Progress
public import CertiFFI.Card.Rules.Release.Export.LineCert.Ldp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Run
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet
public import CertiFFI.Card.Rules.Release.Export.GicPendingMono
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Rules.Release.Export.LineCert.Next
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RetBT
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
/-!
# `Release.Export.D2049.LineCertS3`: joint witnesses (D2189) for the S3-level LineCert exports

The instance is lessThanBit's CT0 witness entry `LtbCt0Witness.stK true` (PC `0x80`, the card's
words `LtbWitness.cardWord` in the code page), the closed model (`SveV1Closed`: `I0`, `hI0`,
`MissingSysValid` and every fact class) and the full inventory. The entry premises are the
landed CT0 entry facts (`chip`, `maintained`, `entryRun`, `cfgScope`, `emu`, `userP`, `cfg0_stK`,
`codeByte_stK`); word 0's static facts are decided. `WithS3Facts` is the fact-class conjunction
every S3-level export's joint type carries (the class binders the D2189 generator keeps).
-/
open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SvebM1b (btLocs cfg_of_seeAgree el0_seeReset eretTop formAvoidsOkPL_mem ldp_gprR)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.S3RebuildStart (EntryRun)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK)
open IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.Export.LineCert (siteReg siteRet siteBl siteLdp LdpView Ready)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
open IsaWitness.Release.Export.Assumptions
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

/-- The closed model gives every fact class at `I0`. -/
private theorem withS3Facts {P : Prop} (h : P) :
    @WithS3Facts _ _ I0 hI0 missingSysValid P :=
  ⟨modelFacts_Kit_Memory_Security, arch_ArchFacts_Translate, arch_ArchFacts_Translate_PropsWalk,
    arch_ArchFacts_Fetch_FetchWord, step_S3ExecSet, step_S3ExecChain, step_S3MemHelpers,
    arch_S3Fetch, modelFacts_Add_PairReads, arch_ArchFacts_Translate_L2_TopAddr,
    arch_ArchFacts_Translate_L2_TopFull, arch_ArchFacts_Translate_L2_TopFrame,
    arch_ArchFacts_Translate_WpDet, arch_ArchFacts_Translate_L2_Loop,
    arch_ArchFacts_Translate_L2_Pre, arch_ArchFacts_Translate_L2_AFDB,
    arch_ArchFacts_Translate_L2_Igp, arch_ArchFacts_Translate_L2_S1Top,
    arch_ArchFacts_Translate_L2_Tail, arch_ArchFacts_Fetch_FetchTransport,
    arch_ArchFacts_Fetch_FetchControl, s3V2Top_Facts, s3V2Top_Leaves,
    arch_ArchFacts_Exception_RestoreAlg, arch_ArchFacts_Exception_RestoreCompose,
    arch_ArchFacts_Exception_RestoreComposeMono, modelFacts_Model_EndOfDecode,
    arch_ArchFacts_Debug_Off_Pmu, step_UserEndFrame, modelFacts_Model_LocFrame_Restore, h⟩

theorem seeReset_s0 : seeReset s0 = s0 := LtbCt0Witness.seeReset_stK true

theorem pc_s0 : s0.regs._PC = 0x80#64 := LtbCt0Witness.pc

theorem word0 : IsaWitness.Release.Export.CodeFetchView.codeWord (cb 0) (cb 1) (cb 2) (cb 3) =
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0 := by decide +kernel

theorem codeAt0 : IsaWitness.Release.Export.CodeFetchView.CodeAtPC s0 s0.regs._PC (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [pc_s0]
  unfold IsaWitness.Release.Export.CodeFetchView.CodeAtPC
  have h := fun i (h0 : 0x80 ≤ i) (hi : i < 0x180) => LtbCt0Witness.codeByte_stK true i h0 hi
  have e1 : (0x80#64 : BitVec 64) + 1 = BitVec.ofNat 64 0x81 := by decide
  have e2 : (0x80#64 : BitVec 64) + 2 = BitVec.ofNat 64 0x82 := by decide
  have e3 : (0x80#64 : BitVec 64) + 3 = BitVec.ofNat 64 0x83 := by decide
  rw [e1, e2, e3]
  exact ⟨(h 0x80 (by omega) (by omega)).1, (h 0x81 (by omega) (by omega)).1,
    (h 0x82 (by omega) (by omega)).1, (h 0x83 (by omega) (by omega)).1,
    (h 0x80 (by omega) (by omega)).2, (h 0x81 (by omega) (by omega)).2,
    (h 0x82 (by omega) (by omega)).2, (h 0x83 (by omega) (by omega)).2⟩

theorem static0 :
    (match classifyForm (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) with
      | some k => (IsaWitness.Release.Export.FormInventory.fullInventory k).isSome | none => false)
      = true ∧
    LdxpOverlap128Word (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) = false ∧
    ImpDefSysWord (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) = false ∧
    EsbWord (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) = false ∧
    WordOK357S (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) ∧
    (classifyForm (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0)).all (fun f0 =>
      (classifyFormAbove f0.seeIndex (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0)).all
        fun f => (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, fun e => ?_, fun e => ?_⟩,
    by decide +kernel⟩
  · have h : (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0 &&& 0xfff00000#32 ==
      0xd5300000#32) = false := by decide +kernel
    rw [e] at h; simp at h
  · have h : (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0 &&& 0xfff00000#32 ==
      0xd5100000#32) = false := by decide +kernel
    rw [e] at h; simp at h

/-- Word 0's `NextWordFacts` at the entry, over the full inventory. -/
theorem next0 : NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory (seeReset s0)
    (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [seeReset_s0]
  obtain ⟨hc, hl, hi, he, h3, hr⟩ := static0
  rw [← word0] at hc hl hi he h3 hr
  refine ⟨LtbCt0Witness.cfg0_stK true, by rw [pc_s0]; decide, codeAt0, ?_, hl, hi, he, h3, ?_⟩
  · revert hc
    cases classifyForm (IsaWitness.Release.Export.CodeFetchView.codeWord (cb 0) (cb 1) (cb 2) (cb 3)) with
    | none => intro h; cases h
    | some k => intro h; exact ⟨k, rfl, h⟩
  · intro f0 f h0 h1
    rw [h0] at hr
    simp only [Option.all_some, h1] at hr
    exact hr

theorem ls64_s0 : featureAt (seeReset s0).regs .FEAT_LS64 = false := by
  rw [seeReset_s0]; decide +kernel

theorem btype_s0 : (seeReset s0).regs.PSTATE.BTYPE = 0#2 := by
  rw [seeReset_s0]; decide +kernel

theorem btn_s0 : Register.BTypeNext.get (seeReset s0).regs = 0#2 := by
  rw [seeReset_s0]; decide +kernel

theorem chip_s0 : ChipPremises (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.chip true
theorem os_s0 : OsMaintainedPremises (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.maintained true
theorem run_s0 : EntryRun (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.entryRun true
theorem cfgScope_s0 : CfgScope (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.cfgScope true
theorem emu_s0 : ModelEmulatorOff (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.emu true
theorem userP_s0 : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.userP true

/-- **D2189 joint witness of `LineCert.lineInit`** at `stK true`. -/
theorem w_lineInit : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (Regs : Nat → Vector (BitVec 64) 31 → Prop) (s : State)
      (e0 e1 e2 e3 : BitVec 8),
      ChipPremises (seeReset s) ∧ OsMaintainedPremises (seeReset s) ∧ EntryRun (seeReset s) ∧
      CfgScope (seeReset s) ∧ ModelEmulatorOff (seeReset s) ∧
      IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s) ∧
      (featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none) ∧
      (∀ (f : Form) (w : FormWitness f), inv f = some w →
        IsaWitness.Release.Export.FormInventory.fullInventory f = some w) ∧
      IsaWitness.Release.Export.CodeFetchView.codeWord e0 e1 e2 e3 = words 0 ∧ NextWordFacts inv (seeReset s) e0 e1 e2 e3 ∧
      (∀ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
        Start real inv s c acc (words 0) sF → Site 0 (seeReset s)) ∧
      (seeReset s).regs.PSTATE.BTYPE = 0#2 ∧
      Register.BTypeNext.get (seeReset s).regs = 0#2 ∧ Regs 0 s.regs.gpr) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨IsaWitness.Release.Export.FormInventory.fullInventory,
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord,
      fun _ _ => True, fun _ _ => True, s0, cb 0, cb 1, cb 2, cb 3,
      chip_s0, os_s0, run_s0, cfgScope_s0, emu_s0, userP_s0,
      fun h => absurd h (by rw [ls64_s0]; decide), fun _ _ h => h, word0, next0,
      fun _ _ _ _ => trivial, btype_s0, btn_s0, trivial⟩⟩

/-- **D2189 joint witness of `LineCert.readyInit`** at `stK true`. -/
theorem w_readyInit : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (s : State)
      (e0 e1 e2 e3 : BitVec 8),
      ChipPremises (seeReset s) ∧ OsMaintainedPremises (seeReset s) ∧ EntryRun (seeReset s) ∧
      CfgScope (seeReset s) ∧ ModelEmulatorOff (seeReset s) ∧
      IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s) ∧
      (featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none) ∧
      (∀ (f : Form) (w : FormWitness f), inv f = some w →
        IsaWitness.Release.Export.FormInventory.fullInventory f = some w) ∧
      IsaWitness.Release.Export.CodeFetchView.codeWord e0 e1 e2 e3 = words 0 ∧ NextWordFacts inv (seeReset s) e0 e1 e2 e3 ∧
      (∀ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
        Start real inv s c acc (words 0) sF → Site 0 (seeReset s)) ∧
      (seeReset s).regs.PSTATE.BTYPE = 0#2 ∧
      Register.BTypeNext.get (seeReset s).regs = 0#2) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨IsaWitness.Release.Export.FormInventory.fullInventory,
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord,
      fun _ _ => True, s0, cb 0, cb 1, cb 2, cb 3,
      chip_s0, os_s0, run_s0, cfgScope_s0, emu_s0, userP_s0,
      fun h => absurd h (by rw [ls64_s0]; decide), fun _ _ h => h, word0, next0,
      fun _ _ _ _ => trivial, btype_s0, btn_s0⟩⟩

/-! ## Piece 2: the cycle-free S3 exports at `stK true` -/

private theorem withS3FactsB {P : Prop} (h : P) : WithS3FactsB P :=
  ⟨modelFacts_Kit_Memory_Security, arch_ArchFacts_Translate, arch_ArchFacts_Translate_PropsWalk,
    arch_ArchFacts_Fetch_FetchWord, step_S3ExecSet, step_S3ExecChain, step_S3MemHelpers,
    arch_S3Fetch, modelFacts_Add_PairReads, arch_ArchFacts_Translate_L2_TopAddr,
    arch_ArchFacts_Translate_L2_TopFull, arch_ArchFacts_Translate_L2_TopFrame,
    arch_ArchFacts_Translate_WpDet, arch_ArchFacts_Translate_L2_Loop,
    arch_ArchFacts_Translate_L2_Pre, arch_ArchFacts_Translate_L2_AFDB,
    arch_ArchFacts_Translate_L2_Igp, arch_ArchFacts_Translate_L2_S1Top,
    arch_ArchFacts_Translate_L2_Tail, arch_ArchFacts_Fetch_FetchTransport,
    arch_ArchFacts_Fetch_FetchControl, s3V2Top_Leaves,
    arch_ArchFacts_Exception_RestoreAlg, arch_ArchFacts_Exception_RestoreCompose,
    arch_ArchFacts_Exception_RestoreComposeMono, modelFacts_Model_EndOfDecode,
    arch_ArchFacts_Debug_Off_Pmu, step_UserEndFrame, modelFacts_Model_LocFrame_Restore, h⟩

private theorem withArmFacts {P : Prop} (h : P) : WithArmFacts P :=
  ⟨arch_S3Fetch, modelFacts_Kit_Memory_Security, arch_ArchFacts_Translate,
    arch_ArchFacts_Translate_PropsWalk, arch_ArchFacts_Fetch_FetchWord, step_S3ExecSet,
    step_S3ExecChain, step_S3MemHelpers, modelFacts_Add_PairReads, step_S3Undef,
    arch_S3ProfileOff, step_StepFacts, h⟩

theorem x30_s0 : ((seeReset s0).regs.gpr[30]).toNat < 2 ^ 55 := by
  rw [seeReset_s0]; decide +kernel

theorem va0 : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn (seeReset s0).regs +
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F = 0x48#64 := by
  rw [seeReset_s0]; decide +kernel

/-- Word 0's 16 bytes at `stK true` (VA `0x48`): all zero. -/
theorem view0 : LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn (seeReset s0).regs +
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F) 0 0 (seeReset s0) := by
  rw [va0, seeReset_s0]
  have key : ∀ i < 16, (0x48#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x48 + i) := by
    decide
  have hb : ∀ i < 16, LtbCt0Witness.secByte true (0x48 + i) =
      (IsaWitness.Release.Export.SvebM1b.pair16 0 0).extractLsb' (8 * i) 8 := by decide +kernel
  refine ⟨LtbCt0Witness.readDescDisjoint_stK true, fun i hi => ?_, fun i hi => ?_, by decide⟩
  · rw [key i hi, LtbCt0Witness.readByte_stK true _ (by omega), hb i hi]
  · rw [key i hi]; exact LtbCt0Witness.normalLeaf_stK true _ (by omega)

theorem hout1 : ¬ CertiFFI.Card.Rules.Release.Export.SvebM1b.InLine 0x80#64 1 0#64 := by
  rintro ⟨k, hk, h⟩
  obtain rfl : k = 0 := by omega
  revert h; decide

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts in
/-- `s4_fetchInstr_stmt`, from the bundled CT0 witness facts. -/
theorem s4F : IsaWitness.Std.Cycle.s4_fetchInstr_stmt :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts in
/-- `CfgAtControlLocal`, from the bundled CT0 witness facts. -/
theorem cclF : IsaWitness.Std.ArchFacts.CfgAtControlLocal :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

section Closed
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts

/-- `S3HypFullG` at the entry (the real-free half of `start_of_entry`). -/
private theorem hyp0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory (seeReset s0) c acc := by
  have N := next0
  obtain ⟨c, acc, hacc, hIn, hoa⟩ := N.hcfg
  have hpa := IsaWitness.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset s0) hoa
  obtain ⟨hW, -, tr, res⟩ := IsaWitness.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := IsaWitness.Release.Export.FormInventory.fullInventory) hacc hIn os_s0.memCfg N.hal hpa
    N.hcode N.hcls N.hldxp N.himp N.hesb N.h357 (fun h => absurd h (by rw [ls64_s0]; decide))
    (fun _ _ h => h)
  have run := run_s0
  exact ⟨c, acc, OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG
    ⟨chip_s0, os_s0, hW, ⟨run.el0, run.aarch64, run.seeClean, run.noTx, hacc, tr, res,
      run.hnoReset, run.hnoIllegal⟩⟩⟩

private theorem hypI0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
      IsaWitness.Release.Export.FormInventory.fullInventory (seeReset s0) c acc := by
  rw [IsaWitness.Release.Export.SvebM1b.canon_eq_full I0 hI0]; exact hyp0

private theorem sr0 (w : BitVec 32) : siteReg w (seeReset s0) := by
  obtain ⟨c, acc, H⟩ := hyp0
  exact LineCert.siteReg_of (inv := IsaWitness.Release.Export.FormInventory.fullInventory)
    s4F w H btype_s0

private theorem sl0 : siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) x0F 0 0
    (seeReset s0) := by
  obtain ⟨c, acc, H⟩ := hyp0
  exact LineCert.siteLdp_of_view (inv := IsaWitness.Release.Export.FormInventory.fullInventory)
    cclF s4F x0F 0 0 _ H
    btype_s0 view0

private theorem ready0 {real : Type} [SailReal real] [SailReal.Laws real] :
    Ready I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord (fun _ _ => True) 0 (seeReset s0) :=
  LineCert.readyInit I0 hI0 _ _ _ s0 chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0 userP_s0
    (fun h => absurd h (by rw [ls64_s0]; decide)) (fun _ _ h => h) word0 next0
    (fun _ _ _ _ => trivial) btype_s0 btn_s0

private theorem harm0 {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k, k < 1 → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
        IsaWitness.Release.Export.FormInventory.fullInventory u c0 acc →
      siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) x0F 0 0 u →
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.FormInventory.fullInventory u
        (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord k) := by
  intro k hk u c0 acc H hs
  obtain rfl : k = 0 := by omega
  exact LineCert.armLdp I0 hI0 _ s4F H _ (by decide +kernel) x0F
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) 0 0 hs

end Closed

/-- **D2189 joint witness of `LineCert.start_of_ready`**: `Ready 0` at `stK true`. -/
theorem w_start_of_ready : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (k : Nat) (s : State),
      Ready I hI (real := real) inv words Site k (seeReset s)) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨_, _, _, 0, s0, ready0⟩⟩

/-- **D2189 joint witness of `LineCert.ready_of_start`**: the entry `Start` at `stK true`. -/
theorem w_ready_of_start : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (k : Nat) (t : State) (c : Translate.Cfg)
      (acc : AccessDescriptor) (sF : State) (e0 e1 e2 e3 : BitVec 8),
      Start real inv t c acc (IsaWitness.Release.Export.CodeFetchView.codeWord e0 e1 e2 e3) sF ∧
      IsaWitness.Release.Export.CodeFetchView.codeWord e0 e1 e2 e3 = words k ∧ NextWordFacts inv (seeReset t) e0 e1 e2 e3 ∧
      Site k (seeReset t) ∧ Register.BTypeNext.get (seeReset t).regs = 0#2 ∧
      (seeReset t).regs.PSTATE.BTYPE = 0#2) :=
  fun {real} _ _ =>
    let ⟨c, acc, sF, B⟩ := start_of_entry (real := real) chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0
      userP_s0 next0 (fun h => absurd h (by rw [ls64_s0]; decide)) (fun _ _ h => h)
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
      ⟨IsaWitness.Release.Export.FormInventory.fullInventory,
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord, fun _ _ => True, 0, s0, c, acc, sF,
        cb 0, cb 1, cb 2, cb 3, B, word0, next0, trivial, btn_s0, btype_s0⟩⟩

/-- **D2189 joint witness of `LineCert.siteReg_of`**: `S3HypFullG` at `stK true`. -/
theorem w_siteReg_of : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3FactsB (∃ (inv : InventoryWitnesses), IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      ∃ (canon : InventoryWitnesses) (u : State) (c : Translate.Cfg) (acc : AccessDescriptor)
        (_w : BitVec 32), S3HypFullG canon inv u c acc ∧ u.regs.PSTATE.BTYPE = 0#2) :=
  let ⟨c, acc, H⟩ := hyp0
  ⟨modelFacts_ForArch, withS3FactsB ⟨_, s4F, _, _, c, acc,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0, H, btype_s0⟩⟩

/-- **D2189 joint witness of `LineCert.siteLdp_of_view`**: word 0's view at `stK true`. -/
theorem w_siteLdp_of_view : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3FactsB (IsaWitness.ModelIface.Step.S3Undef.Facts ∧
      IsaWitness.ModelIface.Arch.S3ProfileOff.Facts ∧ IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (inv : InventoryWitnesses), IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧
      IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      ∃ (canon : InventoryWitnesses) (u : State) (c : Translate.Cfg) (acc : AccessDescriptor)
        (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
        (_w : BitVec 32), S3HypFullG canon inv u c acc ∧ u.regs.PSTATE.BTYPE = 0#2 ∧
        LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x) lo hi u) :=
  let ⟨c, acc, H⟩ := hyp0
  ⟨modelFacts_ForArch, withS3FactsB ⟨step_S3Undef, arch_S3ProfileOff, step_StepFacts, _,
    cclF, s4F, _, _, c, acc,
    x0F, 0, 0, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0, H, btype_s0, view0⟩⟩

/-- **D2189 joint witness of `LineCert.armLdp`**: word 0 at `stK true`. -/
theorem w_armLdp : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Step.S3Undef.Facts ∧
      IsaWitness.ModelIface.Arch.S3ProfileOff.Facts ∧ IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (inv : InventoryWitnesses), IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      ∃ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
        S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧
        ∃ (w : BitVec 32),
          classifyForm w = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form ∧
        ∃ (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields),
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w ∧ x.sf = 1#1 ∧
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false ∧ x.Rn.toNat ≠ 31 ∧
          ∃ (lo hi : BitVec 64), siteLdp w x lo hi u) :=
  fun {_} _ _ =>
    let ⟨c, acc, H⟩ := hypI0
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts ⟨step_S3Undef,
      arch_S3ProfileOff, step_StepFacts, _, s4F, _, c, acc, H,
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0, by decide +kernel, x0F, by decide +kernel,
      by decide, by decide +kernel, by decide, 0, 0, sl0⟩⟩

/-- **D2189 joint witness of `LineCert.armRet`**: a `RET` site at `stK true`. -/
theorem w_armRet : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithArmFacts (∃ (inv : InventoryWitnesses) (u : State) (c0 : Translate.Cfg)
      (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧
      ∃ (w : BitVec 32), classifyForm w = some IsaWitness.Forms.Impl.Forms.Branch.RET.form ∧
      ∃ (x : IsaWitness.Forms.Impl.Forms.Branch.RET.Fields),
        IsaWitness.Forms.Impl.Forms.Branch.RET.encode x = w ∧ siteRet w u) :=
  fun {_} _ _ =>
    let ⟨c, acc, H⟩ := hypI0
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withArmFacts ⟨_, _, c, acc, H, retW,
      by decide +kernel, ⟨30#5⟩, by decide,
      ⟨fun s1 h s' hs => sr0 retW _ s1 h s' hs, x30_s0⟩⟩⟩

/-- **D2189 joint witness of `LineCert.armBl`**: a `BL` site at `stK true`. -/
theorem w_armBl : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithArmFacts (∃ (inv : InventoryWitnesses),
      IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
      ∃ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧
      ∃ (w : BitVec 32), classifyForm w = some IsaWitness.Forms.Impl.Forms.Branch.BL.form ∧
      ∃ (x : BitVec 26), IsaWitness.Forms.Impl.Forms.Branch.BL.encode x = w ∧ siteBl w u) :=
  fun {_} _ _ =>
    let ⟨c, acc, H⟩ := hypI0
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withArmFacts ⟨_,
      modelFacts_Model_LocFrame_Restore, _, c, acc, s4F, H, blW,
      by decide +kernel, 1#26, rfl, fun s1 h s' hs => sr0 blW _ s1 h s' hs⟩⟩

/-- **D2189 joint witness of `LineCert.progress`**: the one-word line of word 0 (an `LDP`) at
`0x80` with exit `0`, its site `siteLdp` (the arm `armLdp`). -/
theorem w_progress : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (inv : InventoryWitnesses),
    IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧ IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧
    ∃ (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts ∧
    IsaWitness.Cycle.Proof.S3V2Top.Leaves ∧
    IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI) ∧
    ∃ (words : Nat → BitVec 32) (n : Nat) (Site : Nat → State → Prop)
      (_Regs : Nat → Vector (BitVec 64) 31 → Prop) (base ret : BitVec 64) (_Fin : State → Prop),
      ¬ CertiFFI.Card.Rules.Release.Export.SvebM1b.InLine base n ret ∧
      (∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
        S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
        IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv u (words k)) ∧
      (∀ k, k < n → IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words k) = true) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, IsaWitness.Release.Export.FormInventory.fullInventory,
    arch_S3Interrupt, step_S3SyncEnd, missingSysValid, modelFacts_ForArch, arch_S3Fetch,
    modelFacts_Add_PairReads, arch_ArchFacts_Exception_RestoreAlg,
    arch_ArchFacts_Exception_RestoreCompose, arch_ArchFacts_Exception_RestoreComposeMono,
    s3V2Top_Leaves, s3V2Top_Facts, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord, 1,
    fun _ u => siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) x0F 0 0 u,
    fun _ _ => True, 0x80#64, 0#64, fun t => t.regs._PC = 0#64, hout1, harm0,
    fun k hk => by obtain rfl : k = 0 := (by omega); decide +kernel⟩

/-! ## Piece 3: a user cycle at `stK true`; the LDP step and the one-word line -/

section Run3
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardNoRetry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts in
/-- `PrimNoSee`, from the bundled CT0 witness facts. -/
theorem pnsF : IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.PrimNoSee :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem quiet0 : QuietPend s0.regs := by
  rw [LtbCt0Witness.regs_stK]; exact LtbCt0Witness.quiet

theorem hout84 : ¬ InLine 0x80#64 1 0x84#64 := by
  rintro ⟨k, hk, h⟩
  obtain rfl : k = 0 := by omega
  revert h; decide

section Closed3
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts

private theorem hav0 : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory (rebuildAvoid ++ btLocs)
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem inv0 {real : Type} [SailReal real] [SailReal.Laws real] :
    LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord site1 regs1 0 s0 :=
  ⟨by show s0.regs.gpr = regsK.gpr; rw [LtbCt0Witness.regs_stK],
    LineCert.readyInit I0 hI0 _ _ _ s0 chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0 userP_s0
      (fun h => absurd h (by rw [ls64_s0]; decide)) (fun _ _ h => h) word0 next0
      (fun _ _ _ _ => sl0) btype_s0 btn_s0⟩

private theorem hnr1 : ∀ k, k < 1 →
    NonRaiserWord (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord k) = true := by
  intro k hk; obtain rfl : k = 0 := by omega
  decide +kernel

/-- **A user cycle at `stK true`** (progress at the one-word line). -/
private theorem cyc0 {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ t, UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t :=
  LineCert.progress I0 hI0 _ _ 1 site1 regs1 0x80#64 0#64
    (fun t => t.regs._PC = 0#64) hout1 harm0 hnr1
    0x80#64 s0 ⟨0, by decide, by decide⟩ pc_s0 (Or.inl ⟨0, by decide, by decide, inv0⟩) quiet0

private theorem last1 {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ s t, s.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * (1 - 1)) →
      LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord site1 regs1 (1 - 1) s →
      UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s t →
      t.regs._PC = 0x84#64 ∧ fin1 t := by
  intro s t hps hI hc
  obtain ⟨hp, hg⟩ := LineCert.ldpStep I0 hI0 _ _ site1 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 0 x0F 0 0 s t
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => h) hI.2 hc
  refine ⟨by rw [hp, hps]; decide, ?_⟩
  show t.regs.gpr = _
  rw [hg, hI.1]
  rfl

private theorem keep1 {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k u t, k < 1 → u.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * k) →
      LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord site1 regs1 k u →
      UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory u t →
      QuietPend u.regs → QuietPend t.regs := by
  intro k u t hk _ hIu hc hq
  obtain rfl : k = 0 := by omega
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 u hIu.2
  have hag := next_agree B
    (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop hav0) hc
  obtain ⟨c0, acc0, H, -⟩ := hIu.2
  have hc0 : ∃ c1, Translate.cfgAt (seeReset u) (seeReset u).regs._PC = some c1 := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
  obtain ⟨c1, hc1⟩ := hc0
  obtain ⟨-, hhcr, -⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc1 hag
  have hh : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get u.regs := hhcr
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨?_, by rw [hh]; exact hq2⟩
  rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono hc with h | h
  · exact h
  · rw [h]; exact hq1

end Closed3

section Closed4
attribute [local instance] missingSysValid

/-- **D2189 joint witness of `LineCert.ldpStep`**: word 0 at `stK true` and a user cycle. -/
theorem w_ldpStep : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Step.S3Undef.Facts ∧
      IsaWitness.ModelIface.Arch.S3ProfileOff.Facts ∧ IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop),
      IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧ IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.PrimNoSee ∧
      IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.CanonSeeClean
        (IsaWitness.Forms.Export.Inventory.canon I hI) ∧
      (∀ (f : Form) (W : FormWitness f), IsaWitness.Forms.Export.Inventory.canon I hI f = some W →
        ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe) ∧
      ∃ (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
        (s t : State),
        classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form ∧
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = words k ∧ x.sf = 1#1 ∧
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false ∧ x.Rn.toNat ≠ 31 ∧
        x.Rt.toNat ≠ 31 ∧ x.Rt2.toNat ≠ 31 ∧ (∀ u, Site k u → siteLdp (words k) x lo hi u) ∧
        Ready I hI (real := real) inv words Site k (seeReset s) ∧ UserCycle real inv s t) :=
  fun {real} _ _ =>
    let ⟨t, hc⟩ := cyc0 (real := real)
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts ⟨step_S3Undef,
      arch_S3ProfileOff, step_StepFacts, IsaWitness.Release.Export.FormInventory.fullInventory,
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord, site1, cclF, s4F, pnsF,
      IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0,
      IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real, 0, x0F, 0, 0, s0, t,
      by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide, by decide,
      by decide, fun _ h => h, inv0.2, hc⟩⟩

private theorem lineRunHyps {real : Type} [SailReal real] [SailReal.Laws real] :
    @LineRunHyps _ _ I0 hI0 missingSysValid modelFacts_ForArch real _ :=
  ⟨IsaWitness.Release.Export.FormInventory.fullInventory, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord,
    site1, regs1, 1, by decide, 0x80#64, 0x84#64, fin1, hout84, harm0, hnr1,
    fun _ hk => absurd hk (by omega), fun _ hk => absurd hk (by omega),
    fun _ _ _ hk => absurd hk (by omega), fun _ _ _ _ _ _ hk => absurd hk (by omega),
    fun _ _ _ hk => absurd hk (by omega), last1, keep1, s0, pc_s0, inv0, quiet0⟩

private theorem lineRunAllHyps {real : Type} [SailReal real] [SailReal.Laws real] :
    @LineRunAllHyps _ _ I0 hI0 missingSysValid modelFacts_ForArch real _ :=
  let ⟨i, w, si, r, n, hn, b, rt, f, _, _, _, h⟩ := lineRunHyps (real := real)
  ⟨i, w, si, r, n, hn, b, rt, f, h⟩

/-- **D2189 joint witness of `LineCert.line_run`**: the one-word line of word 0 at `stK true`
(`Regs`: the entry register file; `Fin`: X8, X11 loaded, the rest kept). -/
theorem w_line_run : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧ LineRunHyps I hI real) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨arch_S3Interrupt, step_S3SyncEnd, lineRunHyps⟩⟩

/-- **D2189 joint witness of `LineCert.line_run_all`**: the line of `w_line_run`. -/
theorem w_line_run_all : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧ LineRunAllHyps I hI real) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨arch_S3Interrupt, step_S3SyncEnd, lineRunAllHyps⟩⟩

end Closed4

end Run3

/-! ## Piece 5: the LDP cycle's frame at `stK true`; word 1 after it -/

section Piece5
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.CardCycle

theorem word1 : IsaWitness.Release.Export.CodeFetchView.codeWord (cb 4) (cb 5) (cb 6) (cb 7) =
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1 := by decide +kernel

private theorem noLs64_1 : ∀ f ∈ ls64Forms,
    matchesForm f (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) = false := by decide +kernel

theorem static1 : LineCert.WordStatic (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) := by
  have hc : classifyForm (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) =
      some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form := by decide +kernel
  have ha : (classifyForm (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1)).all (fun f0 =>
      (classifyFormAbove f0.seeIndex (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1)).all
        fun f => (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome) = true := by
    decide +kernel
  refine ⟨⟨_, hc, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, fun e => ?_, fun e => ?_⟩,
    fun f0 f h0 h1 => ?_, fun f h => ?_, fun see f h => ?_⟩
  · have h : (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1 &&& 0xfff00000#32 ==
      0xd5300000#32) = false := by decide +kernel
    rw [e] at h; simp at h
  · have h : (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1 &&& 0xfff00000#32 ==
      0xd5100000#32) = false := by decide +kernel
    rw [e] at h; simp at h
  · rw [h0] at ha
    simp only [Option.all_some, h1] at ha
    exact ha
  · intro hm
    have hmatch := List.find?_some h
    rw [noLs64_1 f hm] at hmatch
    cases hmatch
  · intro hm
    have hmatch := List.find?_some h
    rw [noLs64_1 f hm, Bool.and_false] at hmatch
    cases hmatch

section Closed5
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts

private theorem hav0R : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory rebuildAvoid
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) :=
  IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop hav0

/-- The LDP cycle at `stK true` moves the PC to `0x84`. -/
private theorem pc1 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    t.regs._PC = s0.regs._PC + 4#64 :=
  (LineCert.ldpStep I0 hI0 _ _ site1 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 0 x0F 0 0 s0 t
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => h) inv0.2 hc).1

/-- **The LDP cycle's low-half read frame** (`SvebM1b.ldp_gprR` at word 0). -/
private theorem frame0 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s0) x := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨-, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := inv0 (real := real)
  have hend := IsaWitness.Release.Export.SvebM1b.kit_hend_of
    (w := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) H hcs hWR hRS hc.1
  obtain ⟨c, acc', sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  have hcfg := cfg_of_seeAgree (next_agree B hav0R hc)
  have sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s0) := by
    rw [seeReset_s0]; exact LtbCt0Witness.readDescDisjoint_stK true
  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := ldp_gprR I0 hI0 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) H hc hel _ hf
    (by decide +kernel) x0F (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (by decide +kernel) (by decide +kernel) 0 0 hsite hend sep hcfg
  exact hfr

private theorem lo55 (i : Nat) (hi : i < 0x180) : (BitVec.ofNat 64 i).getLsbD 55 = false := by
  have h : i % 2 ^ 64 < 2 ^ 55 := by omega
  show (BitVec.ofNat 64 i).toNat.testBit 55 = false
  rw [BitVec.toNat_ofNat]; exact Nat.testBit_lt_two_pow h

/-- **Word 1's facts after the LDP cycle**: the bit-55 half, the code at `0x84` and the fetch
walk's descriptor reads backed. -/
private theorem after0 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    (seeReset t).regs._PC.getLsbD 55 = (seeReset s0).regs._PC.getLsbD 55 ∧
    IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC (cb 4) (cb 5) (cb 6) (cb 7) ∧
    (∀ c, Translate.cfgAt (seeReset s0) (seeReset s0).regs._PC = some c →
      ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t))
        IsaWitness.Std.UserView.fetchAccess (seeReset t).regs._PC).reads, ∀ i < 8,
        ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false) := by
  have hp := pc1 t hc
  have hpt : (seeReset t).regs._PC = BitVec.ofNat 64 0x84 := by
    show t.regs._PC = _; rw [hp, pc_s0] <;> decide
  have hps : (seeReset s0).regs._PC = BitVec.ofNat 64 0x80 := by
    rw [seeReset_s0, pc_s0] <;> decide
  have hr : (seeReset t).regs._PC.getLsbD 55 = (seeReset s0).regs._PC.getLsbD 55 := by
    rw [hpt, hps, lo55 _ (by omega), lo55 _ (by omega)]
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  obtain ⟨sX, t1, c1, t2, c2⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B hav0R hc
  have c2' : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt sX va :=
    fun va => (c2 va).trans (c1 va).symm
  have fr := frame0 t hc
  have rd : ∀ i, 0x80 ≤ i → i < 0x180 →
      Translate.el0ReadByte? (seeReset t) (BitVec.ofNat 64 i) =
        some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.pageByte i) := by
    intro i h0 hi
    rw [el0_seeReset, fr _ (lo55 i hi), seeReset_s0]
    exact (LtbCt0Witness.codeByte_stK true i h0 hi).1
  have fp : ∀ i, 0x80 ≤ i → i < 0x180 →
      (Translate.el0FetchPA? (seeReset t) (BitVec.ofNat 64 i)).isSome := by
    intro i h0 hi
    have h : (Translate.el0FetchPA? (seeReset s0) (BitVec.ofNat 64 i)).isSome := by
      rw [seeReset_s0]; exact (LtbCt0Witness.codeByte_stK true i h0 hi).2
    exact IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t1 c1 h)
  refine ⟨hr, ?_, ?_⟩
  · unfold IsaWitness.Release.Export.CodeFetchView.CodeAtPC
    rw [hpt]
    have e1 : BitVec.ofNat 64 0x84 + 1 = BitVec.ofNat 64 0x85 := by decide
    have e2 : BitVec.ofNat 64 0x84 + 2 = BitVec.ofNat 64 0x86 := by decide
    have e3 : BitVec.ofNat 64 0x84 + 3 = BitVec.ofNat 64 0x87 := by decide
    rw [e1, e2, e3]
    exact ⟨rd 0x84 (by omega) (by omega), rd 0x85 (by omega) (by omega),
      rd 0x86 (by omega) (by omega), rd 0x87 (by omega) (by omega),
      fp 0x84 (by omega) (by omega), fp 0x85 (by omega) (by omega),
      fp 0x86 (by omega) (by omega), fp 0x87 (by omega) (by omega)⟩
  · intro c' hc' a ha i hi
    have hcs : Translate.cfgAt (seeReset s0) (seeReset t).regs._PC = some c' := by
      rw [CertiFFI.Card.Rules.Release.Export.SvebViewKeep.cfgAt_sameHalf (seeReset s0) _
        (seeReset s0).regs._PC hr]
      exact hc'
    have hcx : Translate.cfgAt sX (seeReset t).regs._PC = some c' := (c1 _).trans hcs
    rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t2 hcx,
      IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t1 hcs] at ha
    rw [seeReset_s0] at hcs ha
    obtain ⟨h1, h2⟩ := LtbCt0Witness.readsBacked_stK true _ c' hcs _ a ha i hi
    have h1' : ((seeReset s0).mem.get? (a + i)).isSome := by rw [seeReset_s0]; exact h1
    exact ⟨CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken t2 _
      (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.dom_of_taken t1 _ h1'), h2⟩

/-- **Word 1's `NextWordFacts` after the LDP cycle** (`LineCert.nextWordFacts_of`). -/
private theorem next1 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory (seeReset t)
      (cb 4) (cb 5) (cb 6) (cb 7) :=
  let ⟨hr, hcode, hdesc⟩ := after0 t hc
  LineCert.nextWordFacts_of I0 hI0 _ _ site1 (fun _ _ h => h) 0 s0 t inv0.2 hav0 hc (pc1 t hc)
    static1 word1 hr hcode hdesc

/-- **Word 1's 16-byte view after the LDP cycle** (VA `x0 + 8 = 8`, bytes `1, 0, …`): the read
frame `frame0`, the descriptor and leaf facts carried by `cycle_taken`. -/
private theorem view1 {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t) :
    LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x1F.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x1F) 1 0 (seeReset t) := by
  have hg := (LineCert.ldpStep I0 hI0 _ _ site1 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 0 x0F 0 0 s0 t
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => h) inv0.2 hc).2
  have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x1F.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x1F = 0x8#64 := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [show (seeReset t).regs.gpr = t.regs.gpr from rfl, hg, LtbCt0Witness.regs_stK]
    decide +kernel
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 s0 inv0.2
  obtain ⟨sX, t1, c1, t2, c2⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B hav0R hc
  have c2' : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt sX va :=
    fun va => (c2 va).trans (c1 va).symm
  have fr := frame0 t hc
  have key : ∀ i < 16, (0x8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x8 + i) := by
    decide
  have hb : ∀ i < 16, LtbCt0Witness.secByte true (0x8 + i) =
      (IsaWitness.Release.Export.SvebM1b.pair16 1 0).extractLsb' (8 * i) 8 := by decide +kernel
  have sep0 : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s0) := by
    rw [seeReset_s0]; exact LtbCt0Witness.readDescDisjoint_stK true
  rw [hva]
  refine ⟨CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken t2 c2'
      (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken t1 c1 sep0),
    fun i hi => ?_, fun i hi => ?_, by decide⟩
  · rw [key i hi, el0_seeReset, fr _ (lo55 _ (by omega)), seeReset_s0,
      LtbCt0Witness.readByte_stK true _ (by omega), hb i hi]
  · rw [key i hi]
    have hn : IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s0)
        (BitVec.ofNat 64 (0x8 + i)) := by
      rw [seeReset_s0]; exact LtbCt0Witness.normalLeaf_stK true _ (by omega)
    exact IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t1 c1 hn)

/-- **Word 1's LDP site at the next cycle's start** (`siteLdp_of_view` at `view1`). -/
private theorem site1At {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (hc : UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real IsaWitness.Release.Export.FormInventory.fullInventory t c acc
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) sF)
    (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) x1F 1 0 (seeReset t) :=
  LineCert.siteLdp_of_view (inv := IsaWitness.Release.Export.FormInventory.fullInventory)
    cclF s4F x1F 1 0 _ B.H hbt (view1 t hc)

private theorem ready2 {real : Type} [SailReal real] [SailReal.Laws real] :
    Ready I0 hI0 (real := real) IsaWitness.Release.Export.FormInventory.fullInventory
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord site2 0 (seeReset s0) :=
  LineCert.readyInit I0 hI0 _ _ _ s0 chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0 userP_s0
    (fun h => absurd h (by rw [ls64_s0]; decide)) (fun _ _ h => h) word0 next0
    (fun _ _ _ _ => ⟨fun _ => sl0, fun h => absurd h (by decide)⟩) btype_s0 btn_s0

end Closed5

section Closed6
attribute [local instance] missingSysValid

/-- **D2189 joint witness of `LineCert.nextWordFacts_of`**: word 1 after the LDP cycle at
`stK true`. -/
theorem w_nextWordFacts_of : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop),
      (∀ f, f ∉ ls64Forms →
        (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome → (inv f).isSome) ∧
      ∃ (k : Nat) (s t : State),
        Ready I hI (real := real) inv words Site k (seeReset s) ∧
        FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k) ∧
        UserCycle real inv s t ∧ t.regs._PC = s.regs._PC + 4#64 ∧
        LineCert.WordStatic (words (k + 1)) ∧
        ∃ (e0 e1 e2 e3 : BitVec 8), IsaWitness.Release.Export.CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
          (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 ∧
          IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC e0 e1 e2 e3 ∧
          (∀ c, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c →
            ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t))
              IsaWitness.Std.UserView.fetchAccess (seeReset t).regs._PC).reads, ∀ i < 8,
              ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false)) :=
  fun {real} _ _ =>
    let ⟨t, hc⟩ := cyc0 (real := real)
    let ⟨hr, hcode, hdesc⟩ := after0 t hc
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
      ⟨IsaWitness.Release.Export.FormInventory.fullInventory,
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord, site1, fun _ _ h => h, 0, s0, t, inv0.2,
        hav0, hc, pc1 t hc, static1, cb 4, cb 5, cb 6, cb 7, word1, hr, hcode, hdesc⟩⟩

/-- **D2189 joint witness of `LineCert.rebuild_of_next`**: the two-word line `[LDP, LDP]` at
`stK true`; after the first cycle, the next word's facts from `next1` and its real LDP site
(`site1At`, the view of `(1, 0)` at VA `8`). -/
theorem w_rebuild_of_next : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (n : Nat) (Pre : Nat → State → Prop),
      (∀ k s, Pre k s → Ready I hI (real := real) inv words Site k (seeReset s)) ∧
      (∀ k : Nat, k + 1 < n →
        FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k)) ∧
      (∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop) ∧
      (∀ (k : Nat) (s t : State), k + 1 < n → Pre k s → UserCycle real inv s t →
        ∃ e0 e1 e2 e3 : BitVec 8, IsaWitness.Release.Export.CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
          NextWordFacts inv (seeReset t) e0 e1 e2 e3) ∧
      (∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
        k + 1 < n → Pre k s → UserCycle real inv s t →
        Start real inv t c acc (words (k + 1)) sF →
        (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t)) ∧
      ∃ (k : Nat) (s t : State), k + 1 < n ∧ Pre k s ∧ UserCycle real inv s t) :=
  fun {real} _ _ =>
    let ⟨t, hc⟩ := cyc0 (real := real)
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
      ⟨IsaWitness.Release.Export.FormInventory.fullInventory,
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord, site2, 2, pre2,
        fun k s ⟨hk, hs⟩ => by subst hk hs; exact ready2,
        fun k hk => by obtain rfl : k = 0 := by omega
                       exact hav0,
        fun k hk => by obtain rfl : k = 0 := by omega
                       decide +kernel,
        fun k s t _ ⟨hk0, hs⟩ hct => by
          subst hk0 hs; exact ⟨cb 4, cb 5, cb 6, cb 7, word1, next1 t hct⟩,
        fun k s t _ _ _ _ ⟨hk0, hs⟩ hct B hbt => by
          subst hk0 hs; exact ⟨fun h => absurd h (by decide), fun _ => site1At t hct B hbt⟩,
        0, s0, t, by decide, ⟨rfl, rfl⟩, hc⟩⟩

end Closed6

end Piece5

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
