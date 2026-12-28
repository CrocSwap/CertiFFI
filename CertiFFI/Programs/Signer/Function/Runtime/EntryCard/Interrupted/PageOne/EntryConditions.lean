/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.PatchedStart
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Process
public import CertiFFI.Card.Interrupt.Entry.ChipReady

/-! The start state with the added bytes meets every entry condition. -/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry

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
set_option maxHeartbeats 300000
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)

open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Chip
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)

open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open IsaWitness.Std.Regime IsaWitness.Release.Export.Assumptions

theorem sB_reset : seeReset sB = sB := by rw [sB_mk]; exact reset _
theorem s0_pre : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s0.regs := by
  have now := entryRun memory
  exact ⟨now.el0,now.aarch64,s0_chip.noAArch32Above,s0_chip.aa64el0⟩
theorem sB_data : DataMemoryBacked sB := same.data s0_pre s0_data
theorem sB_chip : IsaWitness.Release.Export.Assumptions.ChipPremises sB := by
  have h := (chip (patch memory)).chip
  rw [reset] at h
  rw [sB_mk]; exact h
theorem sB_os : OsMaintainedPremises sB := by
  have b := sB_data
  rw [sB_mk] at b ⊢
  exact maintained _ b
theorem sB_run : IsaWitness.Release.Export.S3RebuildStart.EntryRun sB := by rw [sB_mk]; exact entryRun _
theorem s0_dit : featureAt s0.regs .FEAT_DIT = true := by decide +kernel
theorem s0_ssbs : featureAt s0.regs .FEAT_SSBS = true := by decide +kernel
theorem s0_bti : featureAt s0.regs .FEAT_BTI = true := by decide +kernel
theorem sB_controls : MemModel.Bridge.EL0.EL0 sB ∧ MachineProfile sB sB := by
  have e : resetSeeV42 sB = sB := sB_reset
  have hc : CertiFFI.Card.Interrupt.Entry.HostCfg (seeReset sB) := by
    rw [sB_mk]; exact host _
  rw [sB_reset] at hc
  exact MachineProfile.ofEntry (s := sB) (e.symm ▸ sB_chip) (e.symm ▸ sB_os) (e.symm ▸ sB_run)
    (e.symm ▸ hc.1) (e.symm ▸ hc.2.1) (e.symm ▸ hc.2.2) (by rw [sB_regs]; exact s0_dit)
    (by rw [sB_regs]; exact s0_ssbs) (by rw [sB_regs]; exact s0_bti)
    (by rw [e, sB_regs]; have h := ready0.next; rw [s0_reset] at h; exact h)
theorem sB_access {F : VA → Prop} : EntryY.AccessOK F kernel sB := by
  have w : CertiFFI.Card.Walk.Walks (seeReset (stateOf .seal)) (seeReset s0) := by
    rw [resetState, s0_reset]; exact .snoc (.refl _) hop0
  exact same.access (accessOfResetWalk (bt := .seal) w)
theorem sB_small : Small sB := by
  intro c hc
  rw [sB_reset, same.cfg, sB_regs] at hc
  exact small0 c (by rw [s0_reset]; exact hc)
theorem sB_sep : ReadDescDisjoint (seeReset sB) := by
  have h := sep0
  rw [s0_reset] at h
  rw [sB_reset]; exact same.sep h

theorem codePA : ∀ i < 8,
    el0ReadPA? s0 (pcA + BitVec.ofNat 64 i) = some (physAt (pcA + BitVec.ofNat 64 i)) ∧
    0x400510804 ≤ physAt (pcA + BitVec.ofNat 64 i) ∧
      isMMIO (physAt (pcA + BitVec.ofNat 64 i)) = false := by
  intro i hi
  have num : (List.range 8).all (fun i => decide (untag (pcA + BitVec.ofNat 64 i) < 2^31) &&
      decide (vpn (pcA + BitVec.ofNat 64 i) * 4096 = page (pcA + BitVec.ofNat 64 i)) &&
      decide (0x400510804 ≤ physAt (pcA + BitVec.ofNat 64 i)) && !isMMIO (physAt
        (pcA + BitVec.ofNat 64 i))) = true := by
    decide +kernel
  have n := List.all_eq_true.mp num i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at n
  obtain ⟨⟨⟨low, pg⟩, below⟩, io⟩ := n
  refine ⟨?_, below, io⟩
  have pas : el0ReadPA? s0 (pcA + BitVec.ofNat 64 i) = el0ReadPA? state (pcA + BitVec.ofNat 64 i) :=
    by
    simp only [el0ReadPA?, cfgEq, memEq]
  rw [pas]
  exact (views (bt := .seal) low (by rw [pg]; exact pairPages i hi)).1
theorem sB_image : Step.CodeImg (seeReset sB) pcA 8 bytes_pair := by
  rw [sB_reset]
  have old := pairImage
  rw [s0_reset] at old
  intro i hi
  obtain ⟨b, f, k⟩ := old i hi
  obtain ⟨pa, below, io⟩ := codePA i hi
  obtain ⟨new, was⟩ := same.byte pa io
  refine ⟨?_, by rw [same.fetchPA]; exact f, same.fetchBacked k⟩
  rw [new, sB_mem, patch_other _ _ (.inr below), ← was]
  exact b
theorem sB_mov : FetchAt sB pcA movWord :=
  ⟨by decide +kernel, movStatic, bytes_pair, fun i hi => sB_image i (by omega), movBytes⟩
theorem sB_ret : FetchAt sB (pcA + 4#64) retWord := by
  refine ⟨by
    decide +kernel, retStatic, fun i => bytes_pair (4 + i), fun i hi => ?_, by decide +kernel⟩
  have h := sB_image (4 + i) (by omega)
  have e : pcA + 4#64 + BitVec.ofNat 64 i = pcA + BitVec.ofNat 64 (4 + i) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [e]; exact h
theorem sB_pc : sB.regs._PC = pcA := by rw [sB_regs]; exact s0_pc

theorem sB_scope : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc sB = some acc ∧
    Translate.InScope sB sB.regs._PC acc c ∧ c.oaBits < 56 := by
  have early := sB_controls.2.early
  have e : resetSeeV42 sB = sB := sB_reset
  rw [e] at early
  have ce : CycleExecReady sB :=
    ⟨⟨sB_os.debugOff, ⟨sB_run.el0, sB_run.aarch64, sB_chip.noAArch32Above, sB_chip.securityEncoding,
      sB_chip.aa64el0, sB_chip.census.pmuCounters⟩, sB_os.cycleReady, early.noReset⟩, early.ns⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (sB_data.cfg sB.regs._PC)
  have back := (sB_image 0 (by decide)).2.2
  rw [sB_reset] at back
  have z : pcA + BitVec.ofNat 64 0 = pcA := by simp
  rw [z, ← sB_pc] at back
  obtain ⟨acc, ha, sc⟩ := fetchScopeAt ce hc (back c hc)
  exact ⟨c, acc, ha, sc, sB_small c (by rw [sB_reset]; exact hc)⟩

theorem sB_ready : Ready sB pcA movWord := by
  have st := movStatic
  have code : CodeAtPC sB sB.regs._PC (bytes_pair 0) (bytes_pair 1) (bytes_pair 2) (bytes_pair 3) :=
    by
    have h := sB_image.codeAt (k := 0) (by decide)
    rw [sB_reset] at h
    simp only [BitVec.add_zero] at h
    rw [sB_pc]; exact h
  rw [← movBytes] at st ⊢
  obtain ⟨cls, l, i, e, k, retry, _, _⟩ := st
  have nextWord : NextWordFacts fullInventory sB (bytes_pair 0) (bytes_pair 1) (bytes_pair 2)
    (bytes_pair 3) :=
    ⟨sB_scope, by rw [sB_pc]; decide +kernel, code, cls, l, i, e, k, retry⟩
  have quiet : QuietPend sB.regs := by rw [sB_regs]; exact ready0.quiet
  have scope : CfgScope sB := by
    have h : CfgScope s0 := by unfold CfgScope; decide +kernel
    unfold CfgScope at h ⊢
    rw [sB_regs]; exact h
  have next : Register.BTypeNext.get (seeReset sB).regs = 0#2 := by
    rw [sB_reset, sB_regs]; have h := ready0.next; rw [s0_reset] at h; exact h
  refine ⟨sB_pc, sB_run.el0, quiet, next,
    by decide +kernel, ⟨bytes_pair 0, bytes_pair 1, bytes_pair 2, bytes_pair 3,rfl,?_⟩,
    fun i hi => (sB_image i (by omega)).2.2,?_⟩
  · rw [sB_reset, ← sB_pc]; exact code
  · exact start_of_entry (s := sB) (by rw [sB_reset]; exact sB_chip)
      (by rw [sB_reset]; exact sB_os) (by rw [sB_reset]; exact sB_run)
      (by rw [sB_reset]; exact scope)
      (by rw [sB_reset, sB_mk]; exact emulator _) (by rw [sB_reset, sB_mk]; exact user _)
      (by rw [sB_reset]; exact nextWord)
      (fun h => by
        rw [sB_reset, sB_regs] at h
        have no : featureAt s0.regs .FEAT_LS64 = false := by decide +kernel
        rw [no] at h; cases h) (fun _ _ h => h)

theorem sB_bt : sB.regs.PSTATE.BTYPE = 0#2 := by
  rw [sB_regs]; have h : s0.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
  exact h
/-- Everything the `mov` cycle asks for holds at the start state of the example. -/
theorem startAt : At (SignerFootprint record) sB sB kernel pcA movWord :=
  ⟨sB_ready, sB_small, sB_sep, sB_bt, sB_controls.1, sB_controls.2, sB_access⟩
theorem startCore : CoreMatches
    (GB10.core IsaWitness.ModelIface.Step.Leak.L3A.Mapped.witnessPe) sB.regs := by
  have f : ∀ m, (mk m).regs = (mk ∅).regs := fun _ => rfl
  rw [sB_mk, f]; exact core.1
/-- The start registers give the feature answers that the inner lemmas ask for. -/
theorem startFacts : CoreFacts sB.regs := OnCore.facts (s := sB) ⟨_, startCore⟩
theorem covers : ∀ j < 8, SignerFootprint record (pcA + BitVec.ofNat 64 j) := by
  intro j hj
  apply CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join.inFoot
  have b : (List.range 8).all (fun j => decide
    ((pcA + BitVec.ofNat 64 j).toNat < 0x50000000)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp b j (List.mem_range.mpr hj))
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
