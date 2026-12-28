/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferBody
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness
public import OSWitness.Standard.V1Cfg
public import OSWitness.Deploy.V1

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
open OSWitness.Machine OSWitness.Standard OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK)

/-- The distinct-operand example leaves word zero at the next instruction.
Both labeling that instruction as a return and using its own PC as the
return address in the invariant are impossible. -/
theorem body_input (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (path : List UInt8) (fp : State → List Buffer)
    (features : ArmFull.Feature → Bool) (runs : RealRun → Prop) :
    ∃ (D : DeploymentConstraints (linuxOS vvar vdso fa)) (t : State),
      EnvChain (linuxOS vvar vdso fa) D (0 : Nat) (kW 0) (stK true) (kW 0) (stK true) ∧
      BodyAt 0x80#64 0#64 0x40#64 regsK.gpr[30] (stK true) ∧
      SailCycleV42 Rat (stK true) t ∧ t.regs._PC = 0x84#64 ∧
      CardEntryS 0x80#64 0#64 0x40#64 t ∧ ResidentX 0x80#64 0#64 0x40#64 t ∧
      BodyAt 0x80#64 0#64 0x40#64 regsK.gpr[30] t ∧ ¬ CardReturned regsK.gpr[30] t ∧
      ¬ BodyAt 0x80#64 0#64 0x40#64 0x84#64 t := by
  let D := V1.v1Deploy (linuxOS vvar vdso fa) path fp (V1Cfg.gb10Chip features)
    (V1Cfg.gb10Chip_agree features _)
    (fun _ _ _ hR hQ hC hE => V1Cfg.v1Maintains hR hQ hC hE) runs
  have chain : EnvChain (linuxOS vvar vdso fa) D (0 : Nat) (kW 0) (stK true) (kW 0) (stK true) :=
    .done ⟨rfl, rfl⟩
  have sys := ct_system true
  have res := resident_of_entry (ct_user true)
  have pre := body_at_pre (F := InFc 0x80#64 0#64 0x40#64)
    (body_of_entry (ct_user true) sys) chain (fun _ h => h)
    ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩ res sys
  obtain ⟨entry, _, _, _, t, _, _, step⟩ := CT0EntryWitness.first_cycle_input
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, inv, _⟩ := entry.1
  have pc : t.regs._PC = 0x84#64 :=
    (bodyAll I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr
      CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat)
      _ _ _ _ _ _ _ _ _ 0 (by decide) _ _ inv step).1
  have noRet : ¬ CardReturned regsK.gpr[30] t :=
    fun h => (ct_user true).retLine ⟨1, by decide, h.2.symm.trans pc⟩
  obtain ⟨post, arm⟩ := body_after_sail pre sys res step.1 step.2.2.2
  refine ⟨D, t, chain, pre, step.1, pc, post.1, post.2, arm.resolve_right noRet, noRet, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, outside, _⟩
  exact outside ⟨1, by decide, rfl⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
