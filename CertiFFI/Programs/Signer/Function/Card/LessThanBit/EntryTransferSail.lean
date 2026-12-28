/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferCycle
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitJoin
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat

open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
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

private theorem classify_fetched {inv : InventoryWitnesses} {p t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State}
    (start : Start Rat inv p c acc w sF)
    (fetched : fetchWord? (seeReset p) (seeReset p).regs._PC = some w)
    (aligned : (seeReset p).regs._PC.toNat % 4 = 0)
    (nonraiser : NonRaiserWord w = true)
    (cycle : OSWitness.Machine.SailCycleV42 Rat p t) (el : t.regs.PSTATE.EL = 0#2) :
    UserCycle Rat inv p t := by
  have H := start.H
  rw [← IsaWitness.Release.Export.SvebM1b.canon_eq_full I0 hI0] at H
  have scope : Translate.InScope (seeReset p) (seeReset p).regs._PC acc c := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset p) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, aligned, H.ready.cfg.debugOff.mdscr.1,
      ⟨acc, c, H.hacc, scope⟩⟩
  exact IsaWitness.Release.Export.CardJoinKit.userCycle_of_run I0 hI0 H start.hcs
    start.hWR start.hRS w fetched sc nonraiser cycle el

/-- T at an entry reached from a fetched, non-raising instruction.
The predecessor may be outside the 35 words. We require the predecessor's
rebuild inputs and word checks, without assuming Ready or a pending-type
fact at the successor. A Linux return still needs a separate argument. -/
theorem after_fetched {inv : InventoryWitnesses} {p t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State}
    (start : Start Rat inv p c acc w sF)
    (fetched : fetchWord? (seeReset p) (seeReset p).regs._PC = some w)
    (aligned : (seeReset p).regs._PC.toNat % 4 = 0)
    (nonraiser : NonRaiserWord w = true)
    (avoid : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (cycle : OSWitness.Machine.SailCycleV42 Rat p t) (el : t.regs.PSTATE.EL = 0#2) :
    IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset t) ∧
      Register.BTypeNext.get (seeReset t).regs = 0#2 ∧ t.regs.«__ThisInstrEnc» ≠ .__T16 := by
  exact after_cycle start avoid (classify_fetched start fetched aligned nonraiser cycle el)

/-- For a word that also preserves the branch-type locations, the
successor's live branch type comes from the predecessor's pending field.
The newly cleared pending field is a separate fact. -/
theorem branch_after_fetched {inv : InventoryWitnesses} {p t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State}
    (start : Start Rat inv p c acc w sF)
    (fetched : fetchWord? (seeReset p) (seeReset p).regs._PC = some w)
    (aligned : (seeReset p).regs._PC.toNat % 4 = 0)
    (nonraiser : NonRaiserWord w = true)
    (avoid : FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ IsaWitness.Release.Export.SvebM1b.btLocs) w)
    (ordinary : w.extractLsb' 12 20 ≠ IsaWitness.Release.Export.SvebM1b.eretTop)
    (cycle : OSWitness.Machine.SailCycleV42 Rat p t) (el : t.regs.PSTATE.EL = 0#2) :
    t.regs.PSTATE.BTYPE = Register.BTypeNext.get (seeReset p).regs ∧
    Register.BTypeNext.get (seeReset t).regs = 0#2 := by
  have step := classify_fetched start fetched aligned nonraiser cycle el
  exact ⟨IsaWitness.Release.Export.SvebM1b.next_btype_s3 start avoid ordinary step, IsaWitness.Release.Export.SvebM1b.next_btypeNext step⟩

/-- The raw EL0-returning Sail arm at any of the 35 ready signer words.
The existing classification proof excludes a raising exit here. An entry to
a higher level followed by a Linux resume is a separate arm of OwnStep. -/
theorem frame_of_ready {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {k : Nat} {p t : State}
    (hk : k < 35)
    (ready : Ready I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset p))
    (cycle : OSWitness.Machine.SailCycleV42 Rat p t) (el : t.regs.PSTATE.EL = 0#2) :
    ∃ c acc sF, Start Rat Words.invNoLs64 p c acc (words k) sF ∧
      FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words k) ∧
      UserCycle Rat Words.invNoLs64 p t := by
  obtain ⟨_, _, _, start⟩ := start_of_ready I0 hI0 Words.invNoLs64 _ _ _ _ _ _ _ _ k p ready
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, fetched, aligned, _⟩ := ready
  refine ⟨_, _, _, start, ?_, classify_fetched start fetched aligned (nonRaiser_words k hk) cycle el⟩
  by_cases h : k + 1 < 35
  · exact IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop
      (Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k h))
  · have last : k = 34 := by omega
    subst k
    exact Words.formAvoidsOkPL_sub Words.invNoLs64_sub Hav.hav_ret

theorem after_sail {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {k : Nat} {p t : State}
    (hk : k < 35)
    (ready : Ready I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset p))
    (cycle : OSWitness.Machine.SailCycleV42 Rat p t) (el : t.regs.PSTATE.EL = 0#2) :
    IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset t) ∧
      Register.BTypeNext.get (seeReset t).regs = 0#2 ∧ t.regs.«__ThisInstrEnc» ≠ .__T16 := by
  obtain ⟨_, _, _, start, avoid, step⟩ := frame_of_ready hk ready cycle el
  exact after_cycle start avoid step

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
