/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorSummary
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Index
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTrust
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WF
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat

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

open CalleeSummary SvebM1b IsaWitness.Release.Export.CodeFetchView
variable {lb pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {img : Image} {s : State}

theorem entryLine (pre : (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3).Pre s)
    (pc : s.regs._PC = img.start lb) :
    Inv I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) 0 s ∧
      XView (img.start lb) pa pb a0 a1 a2 a3 b0 b1 b2 b3 s := by
  obtain ⟨entry, sys, _⟩ := pre
  have body := bodyXV_of_entry I0 hI0 Words.invNoLs64 (real := Rat)
    CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr CT0WF.primNoSee
    (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ entry sys sys.run.el0
    (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
  have x0 : (track s.regs.gpr).x0 = pa := entry.x0
  have x1 : (track s.regs.gpr).x1 = pb := entry.x1
  rw [x0, x1] at body
  obtain ⟨⟨j, hj, pos, inv, view⟩, _⟩ := body
  have h0 : j = 0 := CT0Run.idx_inj hj (by decide) (by rw [← pos, pc]; simp)
  subst j
  exact ⟨inv, view⟩

theorem entryFacts : EntryFacts Rat Words.invNoLs64
    (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3) := by
  intro s pc pre
  obtain ⟨inv, view⟩ := entryLine pre pc
  constructor
  · have hw : codeWord (cb 0 0) (cb 0 1) (cb 0 2) (cb 0 3) = words 0 := by decide +kernel
    refine ⟨_, _, _, _, hw, pre.2.1.cfg0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s.regs._PC.toNat % 4 = 0
      rw [pc]
      exact pre.1.align
    · change IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset s) s.regs._PC _ _ _ _
      rw [pc]
      simpa [summary] using view.1 0 (by decide)
    all_goals rw [hw]
    · obtain ⟨f, hf, ok⟩ := Words.word0_static.1
      exact ⟨f, hf, Words.invNoLs64_of_full _ (Words.form_noLs64 (by decide) hf) ok⟩
    · exact Words.word0_static.2.1
    · exact Words.word0_static.2.2.1
    · exact Words.word0_static.2.2.2.1
    · exact Words.word0_static.2.2.2.2.1
    · intro f g hf hg
      exact Words.invNoLs64_of_full _ (Words.formAbove_noLs64 (by decide) hg)
        (Words.word0_static.2.2.2.2.2 f g hf hg)
  · intro _ _ _ _ _
    obtain ⟨_, _, _, _, _, _, _, _, site, _⟩ := inv.2
    exact site

theorem hyp_of_pre (pre : (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3).Pre s)
    (pc : s.regs._PC = img.start lb)
    (quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs) :
    Hyp I0 hI0 Rat Words.invNoLs64 (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3) s :=
  ⟨pc, pre, (entryLine pre pc).1.2, quiet, pre.1.retLine⟩

theorem entry_region :
    (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3).Region (img.start lb) :=
  ⟨0, by decide, by simp⟩

theorem no_writes : FootprintWritable I0 hI0 Rat Words.invNoLs64
    (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3) :=
  fun _ _ _ h => False.elim h

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
end
