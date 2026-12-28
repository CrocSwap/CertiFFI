/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferQuiet
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferRestoreWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export
open S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false

attribute [local instance] missingSysValid s3V2Top_Facts
attribute [local instance] modelFacts_ForArch modelFacts_Kit_Memory_Security
attribute [local instance] arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk
attribute [local instance] arch_ArchFacts_Fetch_FetchWord step_S3ExecSet
attribute [local instance] step_S3ExecChain step_S3MemHelpers
attribute [local instance] arch_S3Fetch modelFacts_Add_PairReads
attribute [local instance] arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
attribute [local instance] arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre
attribute [local instance] arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp
attribute [local instance] arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
attribute [local instance] arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl
attribute [local instance] s3V2Top_Leaves arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] modelFacts_Model_EndOfDecode arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] step_UserEndFrame modelFacts_Model_LocFrame_Restore
attribute [local instance] step_S3Undef arch_S3ProfileOff
attribute [local instance] arch_S3Interrupt step_S3SyncEnd
attribute [local instance] step_StepFacts arch_ArchFacts_Debug_Config
attribute [local instance] arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open
attribute [local instance] modelFacts_Model_Regime modelFacts_Model_SimdAccess
attribute [local instance] arch_ArchFacts_Open_Translate_IgpCongr

open IsaWitness.Release.Export.CardNoRetry CertiFFI.Card.Rules.Std.Cycle
open OSWitness.Contract OSWitness.Machine OSWitness.Standard OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open LtbSealWitness (stS)
open LtbSealIrqWitness (stQ)
set_option maxRecDepth 20000

theorem sail_of_body {base pa pb ret : BitVec 64} {p : State}
    (body : BodyAt base pa pb ret p)
    (quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend p.regs) :
    ∃ t, SailCycleV42 Rat p t ∧ t.regs.PSTATE.EL = 0#2 := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g, _, _, _, out, _, ⟨j, hj, pc, inv, _⟩, _⟩ := body
  obtain ⟨t, step⟩ := Progress.progress I0 hI0 Words.invNoLs64 (real := Rat)
    a0 a1 a2 a3 b0 b1 b2 b3 g base ret (fun _ => True) CT0WF.s4_fetchInstr out
    _ p ⟨j, hj, pc⟩ rfl (.inl ⟨j, hj, pc, inv⟩) quiet
  exact ⟨t, step.1, step.2.2.2⟩

/-- Interrupt entry, Linux contract resume and an EL0 cycle share the
same registered rseq area. The record does not serve a different thread. -/
theorem quiet_input (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (tid : Nat) :
    ∃ t u, EntryStep Rat stQ t ∧ LinuxQuiet tid FW (kW tid) (userSide stQ) ∧
      LinuxQuiet tid FW (kW tid) (userSide t) ∧
      (linuxOS vvar vdso fa).Event stQ t (kW tid) tid (.resume stS tid (kW tid)) ∧
      SailCycleV42 Rat stS u ∧ u.regs.PSTATE.EL = 0#2 ∧
      LinuxQuiet tid FW (kW tid) (userSide u) ∧ ¬ LinuxQuiet (tid + 1) FW (kW tid) (userSide u) := by
  obtain ⟨t, _, initial, entry, _, event, _, _, _, body, _⟩ := restore_input vvar vdso fa tid
  have q : LinuxQuiet tid FW (kW tid) (userSide stQ) := by
    rw [ExitRWitness.userSide_stQ]
    exact linuxQuiet_kW tid
  obtain ⟨u, cycle, el⟩ := sail_of_body body LtbSealWitnessCT0.quietPend_stS
  have post := body_quiet_sail body (linuxQuiet_kW tid) cycle el
  refine ⟨t, u, entry, q, body_quiet_irq initial q entry, event, cycle, el, post, ?_⟩
  intro wrong
  have eq := post.single.symm.trans wrong.single
  simp at eq

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
