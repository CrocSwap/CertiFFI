/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferKept
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFramed
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
open IsaWitness.Std.UserView.Abi (Image)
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
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Machine
open IsaWitness.Std.UserView.Abi SvebM1b

/-- Carry the original register track and operands until the actual RET. -/
@[expose] def BodyAt (base pa pb ret : BitVec 64) (s : State) : Prop :=
  ∃ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs),
    g0.x0 = pa ∧ g0.x1 = pb ∧ g0.x30 = ret ∧ ¬ InLine base 35 ret ∧ ret.toNat < 2 ^ 55 ∧
    BodyXV I0 hI0 (real := Rat) Words.invNoLs64 (XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3)
      a0 a1 a2 a3 b0 b1 b2 b3 base g0 s

variable {base pa pb ret : BitVec 64} {s t : State}

theorem body_of_entry {a0 a1 a2 a3 b0 b1 b2 b3 lb : BitVec 64} {img : Image}
    (entry : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (sys : CardEntryS base pa pb s) : BodyAt base pa pb ret s := by
  have body := bodyXV_of_entry I0 hI0 Words.invNoLs64 (real := Rat)
    CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr CT0WF.primNoSee
    (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ entry sys sys.run.el0
    (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
  have x0 : (track s.regs.gpr).x0 = pa := entry.x0
  have x1 : (track s.regs.gpr).x1 = pb := entry.x1
  rw [x0, x1] at body
  exact ⟨_, _, _, _, _, _, _, _, _, x0, x1, entry.x30, entry.retLine, entry.retLow, body⟩

theorem body_at_pre {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {k kp : O.K} {F : BitVec 64 → Prop}
    (body : BodyAt base pa pb ret s) (chain : EnvChain O D tid k s kp t)
    (covered : ∀ va, InFc base pa pb va → F va)
    (kept : ViewKept O F k (userSide s) kp (userSide t))
    (resident : ResidentX base pa pb t) (sys : CardEntryS base pa pb t) :
    BodyAt base pa pb ret t := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g, rfl, rfl, rfl, out, low, prior⟩ := body
  exact ⟨a0, a1, a2, a3, b0, b1, b2, b3, g, rfl, rfl, rfl, out, low,
    card_body_env I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr
      CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat)
      base rfl _ _ _ _ _ _ _ _ g prior (envChain_regs chain) covered kept resident sys⟩

/-- An EL0-returning Sail step supplies B2 even on the return instruction.
The other branch keeps the body facts needed for another iteration. -/
theorem body_after_sail (body : BodyAt base pa pb ret s)
    (sys : CardEntryS base pa pb s) (resident : ResidentX base pa pb s)
    (cycle : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) :
    (CardEntryS base pa pb t ∧ ResidentX base pa pb t) ∧
      (BodyAt base pa pb ret t ∨ CardReturned ret t) := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g, rfl, rfl, rfl, out, low,
    ⟨j, hj, pc, inv, view⟩, _⟩ := body
  obtain ⟨_, _, _, start, avoid, step⟩ := frame_of_ready hj inv.2 cycle el
  have post := after_frame_resident sys resident start avoid step
  refine ⟨post, ?_⟩
  have safe := card_stepSafeW I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal
    CT0WF.s4_fetchInstr CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0)
    (CT0WF.canon_drawsSafe I0 hI0 Rat) a0 a1 a2 a3 b0 b1 b2 b3 base g out low
    (fun k hk => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k hk))
    words_noEret Words.invNoLs64_of_full
  have line : InLine base 35 s.regs._PC := ⟨j, hj, pc⟩
  rcases (safe _ s t line rfl (.inl ⟨j, hj, pc, inv, view⟩) step).1 with next | done
  · exact .inl ⟨a0, a1, a2, a3, b0, b1, b2, b3, g, rfl, rfl, rfl, out, low, next, post.1.host⟩
  · exact .inr ⟨el, done.1⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
