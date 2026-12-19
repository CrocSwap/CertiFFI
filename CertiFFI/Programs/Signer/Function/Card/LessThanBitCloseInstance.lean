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
  @card_v1C _ _ CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0 CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecSet
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecChain
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3MemHelpers
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Facts
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Leaves
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_UserEndFrame
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3Undef
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Interrupt
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3SyncEnd
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
    real _ _

end CertiFFI.Programs.Signer.Function.Card.LessThanBitClose
