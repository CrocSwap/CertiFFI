/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RetBT
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.NextAtW
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.NextCode
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SvebM1b (hti_of_s3 kit_hend_of next_btypeNext)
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

private theorem low_bit {x : BitVec 64} (h : x.toNat < 2^55) : x.getLsbD 55 = false := by
  rw [← BitVec.testBit_toNat]
  exact Nat.testBit_lt_two_pow h

variable {t : State}
  (hyp : Hyp I0 hI0 Rat Words.invNoLs64 (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3) s)
include hyp

/-- Rebuild the caller's actual word. Its four bytes, executable mappings
and fetch-walk backing must be present in the entry view. -/
theorem ret_ready (run : RunG (UserCycle Rat Words.invNoLs64) 35 s t) :
    t.regs.PSTATE.BTYPE = 0#2 ∧ Resumes Rat Words.invNoLs64 s t := by
  obtain ⟨u, prev, step⟩ := LineCert.runG_unsnoc run
  obtain ⟨pos, line, _⟩ := prefix_at hyp (by decide) prev
  obtain ⟨_, _, H, scope, retry, rs, fetch, _, site, _⟩ := line.1.2
  have hend := kit_hend_of (w := words 34) H scope retry rs step.1
  have bt := Step.ret_btype_K I0 hI0 CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr CT0WF.primNoSee
    (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat)
    H step (words 34) fetch (by decide +kernel) ⟨30#5⟩ (by decide +kernel)
    site.1 (hti_of_s3 CT0WF.s4_fetchInstr H (words 34)) (by decide +kernel) hend
  refine ⟨bt, next_btypeNext step, ?_⟩
  intro e0 e1 e2 e3 static code backed
  have pc : t.regs._PC = s.regs.gpr[30] := (final_at hyp run).1.1
  have lower := hyp.2.1.1.retLow
  have aligned := hyp.2.1.2.2
  have low (i : Nat) (hi : i < 4) :
      (s.regs.gpr[30] + BitVec.ofNat 64 i).getLsbD 55 = false := by
    apply low_bit
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have all := frame_at hyp (by decide) run
  have ci : Step.CodeImg (seeReset t) s.regs.gpr[30] 4 (Step.img4 e0 e1 e2 e3) := by
    refine Step.CodeImg.keepK all.2.2.1 ?_ (Step.codeImg4 code backed)
    intro i hi
    rw [IsaWitness.Release.Export.SvebM1b.el0_seeReset, IsaWitness.Release.Export.SvebM1b.el0_seeReset]
    exact all.2.2.2 _ (low i hi)
  have last := frame_step (by decide) line step
  have pcT : (seeReset t).regs._PC = s.regs.gpr[30] + BitVec.ofNat 64 0 := by
    change t.regs._PC = _
    simp [pc]
  have range : (seeReset t).regs._PC.getLsbD 55 = (seeReset u).regs._PC.getLsbD 55 := by
    change t.regs._PC.getLsbD 55 = u.regs._PC.getLsbD 55
    rw [pc, low_bit lower, pos]
    have bound := hyp.2.1.1.boundBase
    symm
    apply low_bit
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨bytes, desc⟩ := Step.next_code ci last.2.2.1.1 (k := 0) (by decide) pcT range
  have next := Step.nextWordFacts_atW I0 hI0 Words.invNoLs64 words (Site a0 a1 a2 a3 b0 b1 b2 b3)
    Words.invNoLs64_of_full 34 u t line.1.2 (avoids (by decide)) step
    (by rw [pc]; exact aligned) static range bytes desc
  obtain ⟨_, _, _, start⟩ := start_of_ready I0 hI0 Words.invNoLs64
    a0 a1 a2 a3 b0 b1 b2 b3 34 u line.1.2
  exact ⟨S3RebuildMem.s3RebuildFull start (avoids (by decide)) step next, next⟩

theorem returns_of_run (run : RunG (UserCycle Rat Words.invNoLs64) 35 s t) :
    Returns (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3) s t ∧
    Resumes Rat Words.invNoLs64 s t := by
  obtain ⟨⟨pc, result⟩, quiet⟩ := final_at hyp run
  obtain ⟨regs, sys, _, mem⟩ := frame_at hyp (by decide) run
  obtain ⟨bt, resume⟩ := ret_ready hyp run
  refine ⟨⟨pc, ⟨result, regFrame_of_v1 regs⟩, ⟨?_, regs.2.1.1, ?_⟩, sys,
    fun x low _ => mem x low, bt, quiet⟩, resume⟩
  · intro i hi lo
    apply regs.1 i hi
    simp [WriteSet] <;> omega
  · exact regs.2.1.2.1.trans hyp.2.1.2.1.run.el0

omit hyp in
/-- Every valid direct call has a 35-cycle run. Every run of this
length returns and rebuilds the continuation, and no shorter prefix
can reach the link register. -/
theorem holds : Holds I0 hI0 Rat Words.invNoLs64
    (summary lb img pa pb a0 a1 a2 a3 b0 b1 b2 b3) := by
  refine ⟨?_, ?_, entry_region, entryFacts, no_writes⟩
  · intro u h
    obtain ⟨v, run⟩ := run_exists h 35 (Nat.le_refl _)
    exact ⟨v, run, returns_of_run h run⟩
  · intro u m v h _ run
    constructor
    · intro lt
      exact ⟨m, lt, (prefix_at h lt run).1⟩
    · intro eq
      subst m
      exact returns_of_run h run

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
end
