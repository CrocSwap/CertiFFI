/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferBody
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResumeUser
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
open OSWitness.Machine OSWitness.Standard OSWitness.Contract OSWitness.Deploy

variable {base pa pb ret : BitVec 64} {p t u : State}

theorem body_irq (body : BodyAt base pa pb ret p) (entry : EntryStep Rat p t) :
    t.regs.PSTATE.EL ≠ 3#2 ∧ (entryOf p t).kind ≠ .sync := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨j, hj, pc, inv, _⟩, host⟩ := body
  exact irq_of_bodyV I0 hI0 Words.invNoLs64 CT0WF.s4_fetchInstr _ _ _ _ _ _ _ _ _ _ p t
    ⟨⟨j, hj, pc, inv⟩, host⟩ entry

/-- A kept view from the actual interrupt state recovers the body at the
restored EL0 endpoint. Its system facts and residency remain explicit. -/
theorem body_at_restore {O : OSContract} {k kp : O.K} {F : BitVec 64 → Prop}
    (body : BodyAt base pa pb ret p) (entry : EntryStep Rat p t)
    (covered : ∀ va, InFc base pa pb va → F va)
    (kept : ViewKept O F k (userSide t) kp (userSide u))
    (resident : ResidentX base pa pb u) (sys : CardEntryS base pa pb u) :
    BodyAt base pa pb ret u := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g, rfl, rfl, rfl, out, low, prior⟩ := body
  obtain ⟨el, pc, gp, bt, view⟩ := hRes_user_of_el0 (O := O) I0 hI0 Words.invNoLs64
    CT0WF.s4_fetchInstr base _ _ _ _ _ _ _ _ g k p t u kp prior entry sys.run.el0
    kept covered (fun _ => ⟨sys, resident⟩)
  obtain ⟨⟨j, hj, addr, inv, _⟩, _⟩ := prior
  have restored := card_hInvK I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal
    CT0WF.s4_fetchInstr CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0)
    (CT0WF.canon_drawsSafe I0 hI0 Rat) base rfl _ _ _ _ _ _ _ _ g j hj p u inv addr
    el pc gp bt view sys
  exact ⟨a0, a1, a2, a3, b0, b1, b2, b3, g, rfl, rfl, rfl, out, low,
    ⟨j, hj, pc.trans addr, restored, view⟩, sys.host⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
