/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Landed
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.ReturnFetch

/-! The kernel's return, with no hypothesis left. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Contract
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

open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel (ra kernelRegs u F
  fetched)

theorem afterGpr {s : State} (cyc : SailCycleV42 Rat sB s) : s.regs.gpr = PageOne.ReturnFetch.gS :=
    by
  rw [(afterMov.2 s cyc).gpr]
  have g : sB.regs.gpr = Vector.ofFn pairX := by rw [sB_regs]; exact s0_gpr
  have one : (Vector.ofFn pairX)[1] = 42#64 := Vector.getElem_ofFn _
  simp only [g, one]; rfl

theorem startMem : sB.mem = CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage.patchR
    (memoryOf .seal) := by
  rw [sB_mem, s0_mem]
  have projection : ∀ m, (initial .seal m).mem = m := fun _ => rfl
  have pm : (stateOf .seal).mem = memoryOf .seal := projection _
  exact congrArg CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage.patchR pm

/-- After the `mov` the kernel can take an interrupt and return to a state `t`. No hypothesis
about the return is left. -/
theorem pageOneReturns {s : State} (cyc : SailCycleV42 Rat sB s) : ∃ t, Evaluated s t :=
  landed cyc (by rw [startMem, afterGpr cyc]; exact PageOne.ReturnFetch.fetchOk)

/-- One concrete instance: the premises hold for a state that exists. -/
theorem pageOneExists : ∃ s t, SailCycleV42 Rat sB s ∧ Evaluated s t := by
  obtain ⟨s, cyc⟩ := afterMov.1
  obtain ⟨t, e⟩ := pageOneReturns cyc
  exact ⟨s, t, cyc, e⟩
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
