/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorStep
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.FrameV1
public import CertiFFI.Card.Walk.Table
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Keeps

open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std.UserView.Abi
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

open CalleeSummary SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
variable {lb pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {img : Image} {s : State}

/-- Cumulative frame, including fetch-walk backing for the continuation.
The whole low user read view is preserved, including aliases. -/
@[expose] def Frame (s t : State) : Prop :=
  RegFrameV1 s.regs t.regs ∧ SysFrame s t ∧ Step.Keeps (seeReset s) (seeReset t) ∧
  ∀ x : BitVec 64, x.getLsbD 55 = false → Translate.el0ReadByte? t x = Translate.el0ReadByte? s x

variable {u t : State}

theorem Frame.refl (s : State) : Frame s s :=
  ⟨regFrameV1_refl _, IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _, Step.Keeps.refl _, fun _ _ => rfl⟩

theorem Frame.trans (f : Frame s u) (h : Frame u t) : Frame s t :=
  ⟨regFrameV1_trans f.1 h.1, IsaWitness.Release.Export.CycleKeepsUser.agree_comp f.2.1 h.2.1,
    f.2.2.1.trans h.2.2.1, fun x hx => (h.2.2.2 x hx).trans (f.2.2.2 x hx)⟩

private theorem tls {A B : Regs} (k : Bank_BitVec_64) (h : B.bank_BitVec_64 k = A.bank_BitVec_64 k) :
    Agree [.bBitVec_64 k] A B := by
  intro loc mem
  cases List.mem_singleton.mp mem
  change { B with bank_BitVec_64 := RegMap.set B.bank_BitVec_64 k (A.bank_BitVec_64 k) } = B
  rw [← h]
  exact IsaWitness.Release.Export.TwoRunRegAgree.agree_refl [.bBitVec_64 k] B (.bBitVec_64 k) mem

theorem frame_step {base : BitVec 64} {g : Rs} {k : Nat} (hk : k < 35)
    (line : Running base a0 a1 a2 a3 b0 b1 b2 b3 g k u)
    (step : UserCycle Rat Words.invNoLs64 u t) : Frame u t := by
  have regs := frameV1All I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal
    CT0WF.s4_fetchInstr CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0)
    (CT0WF.canon_drawsSafe I0 hI0 Rat) a0 a1 a2 a3 b0 b1 b2 b3 g k hk u t line.1 step
  obtain ⟨_, _, _, start⟩ := start_of_ready I0 hI0 Words.invNoLs64
    a0 a1 a2 a3 b0 b1 b2 b3 k u line.1.2
  have cfg := next_agree start (avoids hk) step
  obtain ⟨_, first, second⟩ := Step.cycle_hops start (avoids hk) step
  refine ⟨regs, ?_, (Step.Keeps.of_hop first).trans (Step.Keeps.of_hop second), ?_⟩
  · intro loc mem
    rcases List.mem_append.mp mem with h | h
    · exact cfg loc h
    rcases List.mem_cons.mp h with rfl | h
    · exact tls (A := (seeReset u).regs) (B := (seeReset t).regs) .TPIDR_EL0
        regs.2.2.2.2.2.1 _ (by simp)
    · exact tls (A := (seeReset u).regs) (B := (seeReset t).regs) .TPIDRRO_EL0
        regs.2.2.2.2.2.2 _ h
  · exact body_read_frame I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal
      CT0WF.s4_fetchInstr CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0)
      (CT0WF.canon_drawsSafe I0 hI0 Rat) base g.x0 g.x1 a0 a1 a2 a3 b0 b1 b2 b3 g
      k u t hk (avoids hk) line.1 line.2 step

theorem frame_at
    (hyp : Hyp I0 hI0 Rat Words.invNoLs64 (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3) s)
    {m : Nat} (le : m ≤ 35) (run : RunG (UserCycle Rat Words.invNoLs64) m s t) : Frame s t := by
  induction m generalizing t with
  | zero => cases run; exact Frame.refl _
  | succ m ih =>
    obtain ⟨u, before, step⟩ := LineCert.runG_unsnoc run
    have hk : m < 35 := le
    exact (ih (by omega) before).trans (frame_step hk (prefix_at hyp hk before).2.1 step)

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
end
