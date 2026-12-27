/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitCite
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBitClose
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

set_option linter.defProp false in
/-- `card_v1C` closed over its typeclass premises (R7a), at the SveV1Closed instance. -/
def card_v1C_closed (real : Type) [Sail.SailReal real] [Sail.SailReal.Laws real] :=
  @card_v1C _ _ IsaWitness.Release.Export.SveV1Closed.I0 CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0
    IsaWitness.Release.Export.SveV1Closed.missingSysValid
    IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
    IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
    IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
    IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
    IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
    IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
    IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
    IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
    IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
    IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
    IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
    IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
    IsaWitness.Release.Export.SveV1Closed.step_S3Undef
    IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
    IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
    IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
    IsaWitness.Release.Export.SveV1Closed.step_StepFacts
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
    real _ _

end CertiFFI.Programs.Signer.Function.Card.LessThanBitClose
