/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.StartReady
public import CertiFFI.Card.Entry.CallSafety.Static
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Card.Walk.Orr
public import CertiFFI.Card.Walk.DirectReady

/-! The first cycle, `mov x0, x1`, from the start state. -/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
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
set_option maxHeartbeats 3500000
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

open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety.Static
open IsaWitness.Std (State)

theorem hop0 : Step.Hop state s0 := ⟨takenInv_edit _ _ _, cfgEq⟩
theorem byteEq (v : BitVec 64) : el0ReadByte? s0 v = el0ReadByte? state v := by
  simp only [el0ReadByte?, cfgEq, memEq, s0_mem]
theorem pairPages : ∀ i < 8, pageClass (page (pcA + BitVec.ofNat 64 i)) = some (false,true) := by
  have text : (List.range 8).all (fun i =>
      pageClass (page (pcA + BitVec.ofNat 64 i)) == some (false,true)) = true := by decide +kernel
  exact fun i hi => eq_of_beq (List.all_eq_true.mp text i (List.mem_range.mpr hi))
theorem pcA_eq : pcA = BitVec.ofNat 64 (bias + moveReturnOff) := by decide +kernel
theorem pairImage : Step.CodeImg (seeReset s0) pcA 8 bytes_pair := by
  have h := codeImage (p := pcA) (n := 8) pairPages
  rw [resetState] at h
  rw [s0_reset]
  have k := Step.CodeImg.keep hop0 (⟨IsaWitness.Release.Export.S3RebuildMem.takenInv_refl s0, fun _ => rfl⟩ : Step.Hop s0 s0)
    (fun i _ => byteEq (pcA + BitVec.ofNat 64 i)) h
  intro i hi
  have b : virtualByte (pcA + BitVec.ofNat 64 i) = bytes_pair i := by
    rw [pcA_eq]; exact virtual_pair i hi
  have q := k i hi
  exact ⟨q.1.trans (congrArg some b), q.2⟩
theorem sep0 : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s0) := by
  rw [s0_reset]; exact hop0.rdd readDescDisjoint
theorem small0 : Small s0 := by
  intro c hc
  rw [s0_reset, cfgEq] at hc
  obtain ⟨d,hd,low,_⟩ := lowConfig (bt := .seal) (v := s0.regs._PC) (by rw [s0_pc]; decide +kernel)
  have e : cfgAt state s0.regs._PC = some d := hd
  rw [e] at hc
  cases hc
  exact low.oa.2
theorem movStatic : LineCert.WordStatic movWord := static_of_check (by decide +kernel)
theorem retStatic : LineCert.WordStatic retWord := static_of_check (by decide +kernel)
theorem movFetch : FetchAt s0 pcA movWord :=
  ⟨by decide +kernel, movStatic, bytes_pair, fun i hi => pairImage i (by omega), by decide +kernel⟩
theorem retFetch : FetchAt s0 (pcA + 4#64) retWord := by
  refine ⟨by
    decide +kernel, retStatic, fun i => bytes_pair (4 + i), fun i hi => ?_, by decide +kernel⟩
  have h := pairImage (4 + i) (by omega)
  have e : pcA + 4#64 + BitVec.ofNat 64 i = pcA + BitVec.ofNat 64 (4 + i) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [e]; exact h
theorem movAt : CodeAtPC s0 s0.regs._PC (bytes_pair 0) (bytes_pair 1) (bytes_pair 2)
    (bytes_pair 3) := by
  have h := pairImage.codeAt (k := 0) (by decide)
  rw [s0_reset] at h
  simp only [BitVec.add_zero] at h
  exact h
theorem movBytes : codeWord (bytes_pair 0) (bytes_pair 1) (bytes_pair 2) (bytes_pair 3) = movWord :=
    by decide +kernel

theorem ready0 : Ready s0 pcA movWord := by
  have st := movStatic
  rw [← movBytes] at st ⊢
  obtain ⟨cls, l, i, e, k, retry, _, _⟩ := st
  have nextWord : NextWordFacts fullInventory s0 (bytes_pair 0) (bytes_pair 1) (bytes_pair 2)
    (bytes_pair 3) :=
    ⟨s0_cfg, by change pcA.toNat % 4 = 0; decide +kernel, movAt, cls, l, i, e, k, retry⟩
  have quiet : QuietPend s0.regs := by unfold QuietPend; decide +kernel
  have scope : CfgScope s0 := by unfold CfgScope; decide +kernel
  refine ⟨rfl,rfl,quiet,?_,nextWord.hal,⟨bytes_pair 0, bytes_pair 1, bytes_pair 2,
    bytes_pair 3,rfl,?_⟩,
    fun i hi => (pairImage i (by omega)).2.2,?_⟩
  · rw [s0_reset]; rfl
  · rw [s0_reset]; exact movAt
  · exact start_of_entry (s := s0) (PageOne.chip memory).chip
      (by rw [s0_reset]; exact PageOne.maintained memory s0_data)
      (by rw [s0_reset]; exact PageOne.entryRun memory)
      (by rw [s0_reset]; exact scope)
      (by rw [s0_reset]; exact PageOne.emulator memory)
      (by rw [s0_reset]; exact PageOne.user memory)
      (by rw [s0_reset]; exact nextWord)
      (fun h => by rw [s0_reset] at h; exact absurd h (by decide +kernel)) (fun _ _ h => h)
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
