/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.ContractCard
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFrameNC
/-!
# CertiFFI.Programs.Signer.Function.Card.ContractCardProofs

Contract claim 3 PROVED at the closed instance (`card_v1C'_launched_nc_claim`): the generic
`card_v1C'_launched_nc` at `I0`, `inv := Words.invNoLs64`, `real := Rat`, the five model facts
discharged as in `LessThanBitClose`.
-/
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.ContractCard
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
section Inst
open IsaWitness.Release.Export.SveV1Closed
attribute [local instance] missingSysValid
attribute [local instance] modelFacts_ForArch
attribute [local instance] modelFacts_Kit_Memory_Security
attribute [local instance] arch_ArchFacts_Translate
attribute [local instance] arch_ArchFacts_Translate_PropsWalk
attribute [local instance] arch_ArchFacts_Fetch_FetchWord
attribute [local instance] step_S3ExecSet
attribute [local instance] step_S3ExecChain
attribute [local instance] step_S3MemHelpers
attribute [local instance] arch_S3Fetch
attribute [local instance] modelFacts_Add_PairReads
attribute [local instance] arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] arch_ArchFacts_Translate_WpDet
attribute [local instance] arch_ArchFacts_Translate_L2_Loop
attribute [local instance] arch_ArchFacts_Translate_L2_Pre
attribute [local instance] arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] arch_ArchFacts_Translate_L2_Igp
attribute [local instance] arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] arch_ArchFacts_Translate_L2_Tail
attribute [local instance] arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] arch_ArchFacts_Fetch_FetchControl
attribute [local instance] s3V2Top_Facts
attribute [local instance] s3V2Top_Leaves
attribute [local instance] arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] modelFacts_Model_EndOfDecode
attribute [local instance] arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] step_UserEndFrame
attribute [local instance] modelFacts_Model_LocFrame_Restore
attribute [local instance] step_S3Undef
attribute [local instance] arch_S3ProfileOff
attribute [local instance] arch_S3Interrupt
attribute [local instance] step_S3SyncEnd
attribute [local instance] step_StepFacts
attribute [local instance] arch_ArchFacts_Debug_Config
attribute [local instance] arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] arch_Fetch_Receipt_Lo32_Open
-- the 3 named closed instances, preferred over the anonymous instFacts_73/74 and Internal
-- openIgpFacts (C-card, burn-3 FAIL e76ba76; as LessThanBitClose Frame)
attribute [local instance high] arch_ArchFacts_Open_Translate_IgpCongr
attribute [local instance high] modelFacts_Model_Regime
attribute [local instance high] modelFacts_Model_SimdAccess

/-- **Claim 3.** -/
theorem card_v1C'_launched_nc_closed : card_v1C'_launched_nc_claim := by
  intro vvar vdso fa D tidOf main F base lb img sealOff entryPC AtLaunch hFlow hTV
  exact card_v1C'_launched_nc (I := IsaWitness.Release.Export.SveV1Closed.I0)
    (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
    (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
    (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
    (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean
      (I := IsaWitness.Release.Export.SveV1Closed.I0)
      (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
    (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe
      (I := IsaWitness.Release.Export.SveV1Closed.I0)
      (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
    base lb img rfl sealOff hFlow hTV

end Inst
end CertiFFI.Programs.Signer.Function.Card.ContractCard
