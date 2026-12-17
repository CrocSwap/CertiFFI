module
public import CertiFFI.Generic.Card.LessThanBit.CT0ExportWitness
public import IsaWitness.Release.Export.SveV1Closed
public import Sail.AbstractRealRat

/-! # CT0 witnesses closed over their class premises (D2122, reviewer-2 04:40Z)

`ct0C_nonvacuous` (CT0's two-run non-vacuity) and `ct0_exports_nonvacuous` (the D2049 instances of
the D2122 exports at CT0's first cycle) at the `SveV1Closed` instance (`I0`, `hI0`, every model
fact class by its exported closed value; `real := Rat`), as master's `LessThanBitClose`. No class
binders.
-/

@[expose] public noncomputable section
namespace CertiFFI.Generic.Card.LessThanBit.CT0Close
open CertiFFI.Generic.Card.LessThanBit
set_option autoImplicit false
open IsaWitness.Release.Export

attribute [local instance] SveV1Closed.missingSysValid
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance high] SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- **CT0 two-run non-vacuity, closed**: `ct0C_nonvacuous` at `SveV1Closed`, `real := Rat`. -/
theorem ct0C_nonvacuous' :
    type_of% (CT0Run.ct0C_nonvacuous (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) (real := Rat)) :=
  CT0Run.ct0C_nonvacuous (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) (real := Rat)

/-- **The D2122 exports' D2049 instances at CT0's first cycle, closed.** -/
theorem ct0_exports_nonvacuous' (k : Bool) :
    type_of% (CT0ExportWitness.ct0_exports_nonvacuous (I := SveV1Closed.I0) (hI := SveV1Closed.hI0)
      (real := Rat) k) :=
  CT0ExportWitness.ct0_exports_nonvacuous (I := SveV1Closed.I0) (hI := SveV1Closed.hI0)
    (real := Rat) k

end CertiFFI.Generic.Card.LessThanBit.CT0Close
