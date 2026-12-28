/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferBody
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open CertiFFI.Card.Interrupt.Entry (CardReturned)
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
open OSWitness.Machine SvebM1b
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK secK)

private theorem reach_last {base pa pb ret : BitVec 64} {t : State} (n : Nat) :
    ∀ (j : Nat) (s : State), j + n = 34 →
    s.regs._PC = base + BitVec.ofNat 64 (4 * j) →
    BodyAt base pa pb ret s → CardEntryS base pa pb s → ResidentX base pa pb s →
    RunG (UserCycle Rat Words.invNoLs64) (n + 1) s t →
    ∃ u, RunG (UserCycle Rat Words.invNoLs64) n s u ∧
      u.regs._PC = base + BitVec.ofNat 64 (4 * 34) ∧
      BodyAt base pa pb ret u ∧ CardEntryS base pa pb u ∧ ResidentX base pa pb u ∧
      UserCycle Rat Words.invNoLs64 u t := by
  induction n with
  | zero =>
    intro j s count pc body sys res run
    have eq : j = 34 := by omega
    subst j
    cases run with
    | succ step tail =>
      cases tail
      exact ⟨_, .zero _, pc, body, sys, res, step⟩
  | succ n ih =>
    intro j s count pc body sys res run
    cases run with
    | @succ _ _ u _ step tail =>
      obtain ⟨post, arm⟩ := body_after_sail body sys res step.1 step.2.2.2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, out, _, ⟨k, hk, hpc, inv, _⟩, _⟩ := body
      have hj : j + 1 < 35 := by omega
      have eq : k = j := CT0Run.idx_inj hk (by omega) (hpc.symm.trans pc)
      subst k
      have next : u.regs._PC = base + BitVec.ofNat 64 (4 * (j + 1)) := by
        obtain ⟨hp, _⟩ := bodyAll I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal
          CT0WF.s4_fetchInstr CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0)
          (CT0WF.canon_drawsSafe I0 hI0 Rat) _ _ _ _ _ _ _ _ _ j hj _ _ inv step
        rw [hp]
        exact pc_next _ _ j pc
      have inside := arm.resolve_right (fun h => out ⟨j + 1, hj, h.2.symm.trans next⟩)
      obtain ⟨p, preRun, rest⟩ := ih (j + 1) u (by omega) next inside post.1 post.2 tail
      exact ⟨p, .succ step preRun, rest⟩

/-- The same comparator model reaches word 34, takes RET, retains its
read and fetch residency, and can no longer satisfy the body predicate. -/
theorem return_input :
    ∃ u t, RunG (UserCycle Rat Words.invNoLs64) 34 (stK true) u ∧
      u.regs._PC = 0x108#64 ∧ BodyAt 0x80#64 0#64 0x40#64 regsK.gpr[30] u ∧
      CardEntryS 0x80#64 0#64 0x40#64 u ∧ ResidentX 0x80#64 0#64 0x40#64 u ∧
      SailCycleV42 Rat u t ∧ CardEntryS 0x80#64 0#64 0x40#64 t ∧
      ResidentX 0x80#64 0#64 0x40#64 t ∧ CardReturned regsK.gpr[30] t ∧
      ¬ BodyAt 0x80#64 0#64 0x40#64 regsK.gpr[30] t := by
  obtain ⟨low, a, b, pub, ⟨t, run⟩, _⟩ := CT0Run.ct0C_nonvacuous
    (I := I0) (hI := hI0) (real := Rat)
  obtain ⟨_, _, _, pc, _⟩ := CT0Close.ct0C_closed 0x80#64 0#64 0x40#64 secK
    CT0Entry.r0K _ _ t low a b pub run
  have initial := body_of_entry (ct_user true) (ct_system true)
  obtain ⟨u, preRun, last, body, sys, res, step⟩ := reach_last 34 0 _ rfl rfl initial
    (ct_system true) (resident_of_entry (ct_user true)) run
  obtain ⟨post, arm⟩ := body_after_sail body sys res step.1 step.2.2.2
  have outside : ¬ BodyAt 0x80#64 0#64 0x40#64 regsK.gpr[30] t := by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, out, _, ⟨j, hj, addr, _⟩, _⟩
    exact out ⟨j, hj, pc.symm.trans addr⟩
  exact ⟨u, t, preRun, last, body, sys, res, step.1, post.1, post.2, arm.resolve_left outside, outside⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
