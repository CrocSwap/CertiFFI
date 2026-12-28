/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferBody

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
open OSWitness.Contract OSWitness.Machine OSWitness.Standard
variable {base pa pb ret : BitVec 64} {p t : State} {tid : Nat}
  {F : BitVec 64 → Prop} {k : OSWitness.Linux.LinuxK}
  (body : BodyAt base pa pb ret p) (quiet : LinuxQuiet tid F k (userSide p))
include body quiet

/-- The comparator's read frame preserves the rseq field on EL0 cycles. -/
theorem body_quiet_sail (cycle : SailCycleV42 Rat p t) (el : t.regs.PSTATE.EL = 0#2) :
    LinuxQuiet tid F k (userSide t) := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g, _, _, _, _, _, ⟨j, hj, _, inv, view⟩, _⟩ := body
  obtain ⟨_, _, _, _, avoid, step⟩ := frame_of_ready hj inv.2 cycle el
  exact linuxQuiet_of_memLow (body_read_frame I0 hI0 Words.invNoLs64
    CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0)
    (CT0WF.canon_drawsSafe I0 hI0 Rat) base pa pb a0 a1 a2 a3 b0 b1 b2 b3 g
    j p t hj avoid inv view step) quiet

/-- At an interrupt this is the saved user view before the kernel event. -/
theorem body_quiet_irq (entry : EntryStep Rat p t) : LinuxQuiet tid F k (userSide t) := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g, _, _, _, _, _, ⟨j, hj, pc, inv, _⟩, host⟩ := body
  exact entryQ_of_route I0 hI0 Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 base g
    (exit_of_body I0 hI0 Words.invNoLs64 CT0WF.s4_fetchInstr a0 a1 a2 a3 b0 b1 b2 b3 base g)
    (fun s u h e => (irq_of_bodyV I0 hI0 Words.invNoLs64 CT0WF.s4_fetchInstr
      a0 a1 a2 a3 b0 b1 b2 b3 base g s u h e).1)
    k p t quiet ⟨⟨j, hj, pc, inv⟩, host⟩ entry

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
