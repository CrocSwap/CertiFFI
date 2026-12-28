/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResident
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ContentView
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryBridge
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WF
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferSail
public import CertiFFI.Card.Rules.Release.Export.UserCallView
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
open IsaWitness.Std.UserView.Abi (Image)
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
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
open IsaWitness.Std.UserView.Abi CertiFFI.Card.OS.Standard

variable {O : OSContract} {k k' : O.K} {F : BitVec 64 → Prop}
  {a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb : BitVec 64} {img : Image} {s t : State}
  (entry : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
  (covered : ∀ va, InFc base pa pb va → F va)
  (kept : ViewKept O F k (userSide s) k' (userSide t))
  (resident : ResidentX base pa pb t)
include entry covered kept resident

/-- At the first own action, the kept content and endpoint residency recover
the original ABI entry, even across a change of physical mapping. -/
theorem entry_of_kept (el : t.regs.PSTATE.EL = 0#2) :
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide t) := by
  have mem (va) (h : InFc base pa pb va) : (userSide t).mem va = (userSide s).mem va := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((resident_of_entry entry).1 va h)
    have rd : (userSide s).mem va = some b := hb
    exact (read_of_content O (k := k') (u := userSide t) ((kept.2.2 va (covered va h)).trans
      (content_of_mem O (k := k) rd)) (resident.1 va h)).trans rd.symm
  refine ⟨?_, ?_, ?_, ?_, entry.retOut, entry.retLine, entry.retLow, ⟨entry.code.1, ?_⟩,
    entry.codeIs, entry.start, ?_, ?_, entry.boundA, entry.boundB, entry.boundBase,
    entry.align, ?_, ?_⟩
  · simpa only [abiView, kept.1] using entry.pc
  · simpa only [abiView, kept.1] using entry.x0
  · simpa only [abiView, kept.1] using entry.x1
  · simpa only [abiView, kept.1] using entry.x30
  · intro j hj
    have bound : j < 140 := by rw [entry.codeIs, codeBytes_length] at hj; exact hj
    have rd := (entry.code.2 j hj).1
    rw [entry.start] at rd ⊢
    refine ⟨(mem _ (.inl ⟨j, bound, rfl⟩)).trans rd, ?_⟩
    rw [abiView_userSide t el, IsaWitness.Release.Export.SvebAbiView.abiView_exec]
    exact resident.2 j bound
  · intro i hi
    refine (IsaWitness.Std.UserView.Abi.Laws.read64_congr (v := abiView (userSide s)) ?_).trans (entry.objA i hi)
    intro j hj
    rw [addr_addr, Nat.add_assoc, addr_eq]
    exact mem _ (.inr ⟨8 * i + j, by omega, .inl rfl⟩)
  · intro i hi
    refine (IsaWitness.Std.UserView.Abi.Laws.read64_congr (v := abiView (userSide s)) ?_).trans (entry.objB i hi)
    intro j hj
    rw [addr_addr, Nat.add_assoc, addr_eq]
    exact mem _ (.inr ⟨8 * i + j, by omega, .inr rfl⟩)
  · rw [kept.1]; exact entry.btype
  · rw [kept.1]; exact entry.il

/-- Supply the exact word-zero operands for the first Sail frame. -/
theorem ready_of_kept (sys : CardEntryS base pa pb t) :
    Ready I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 0 (seeReset t) := by
  have el : t.regs.PSTATE.EL = 0#2 := sys.run.el0
  have user := entry_of_kept entry covered kept resident el
  obtain ⟨⟨j, hj, hpc, inv, _⟩, _⟩ := bodyXV_of_entry I0 hI0 Words.invNoLs64 (real := Rat)
    CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr CT0WF.primNoSee
    (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ user sys el
    (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
  have h0 : t.regs._PC = base + BitVec.ofNat 64 (4 * 0) := by
    rw [CT0EntryBridge.pc_eq user el]; simp
  have eq : j = 0 := CT0Run.idx_inj hj (by decide) (hpc.symm.trans h0)
  subst j
  exact inv.2

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
