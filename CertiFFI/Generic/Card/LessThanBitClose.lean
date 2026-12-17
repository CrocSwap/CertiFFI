/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBitCite
public import CertiFFI.Generic.Card.LessThanBitFrame
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Step.Export.CallNoSee
public import IsaWitness.ModelIface.Step.Export.ModelCallsNoSee
public import IsaWitness.Release.Export.CanonDraws
public import Sail.AbstractRealRat
public import IsaWitness.Release.Export.SveV1Closed
@[expose] public noncomputable section
namespace CertiFFI.Generic.Card.LessThanBitClose
open CertiFFI.Generic.Card.LessThanBit
set_option linter.defProp false in
/-- `card_v1C` closed over its typeclass premises (R7a), at the SveV1Closed instance. -/
def card_v1C_closed (real : Type) [Sail.SailReal real] [Sail.SailReal.Laws real] :=
  @card_v1C _ _ IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0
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
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
    IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
    IsaWitness.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
    real _ _
#print axioms card_v1C_closed

section Frame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
-- the 3 named closed instances (sve-byte 9c578ba56, repin 4), preferred over the anonymous
-- `instFacts_73/74` and Internal `openIgpFacts` that resolution otherwise picks (C-card)
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- **THE claim (boss 22:58Z)**: `card_v1C'` (the frame instance, `CardLtbV1F`) closed over its
typeclass premises at the SveV1Closed instance, with `inv := invNoLs64` (`hfull := rfl`), `real := Rat`
(D2045) and the five model facts discharged by their IsaWitness Export theorems (l6-prove 23:31Z).
Remaining: `D` (v1Deploy obligations, decision pending), `hFlow` (F in the low half) and `TrustV`. High-half frame OPEN (SVEB-HIGHHALF-FRAME); d8-d15 across resume not claimed. -/
theorem card_v1C'_closed {vvar vdso fa D tidOf main F} :
    type_of% (card_v1C' (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)) :=
  card_v1C' (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
#print axioms card_v1C'_closed

/-- The launch-bound Card head `card_v1C'_launched` (`CardLtbV1Launched`, premise `TrustVL`) closed
exactly as `card_v1C'_closed`: SveV1Closed instance (named closed instances), `inv := invNoLs64`,
`real := Rat`, the five model facts discharged by their IsaWitness Export theorems. The deployment
data (`D`, `F`, `entryPC`, `AtLaunch`, `base`, `lb`, `img`, `sealOff`, `hFlow`, `hTV`) stay generic: a
program instantiates them without importing IsaWitness (l6-prove 01:26Z, CardClosed). -/
theorem card_v1C'_launched_closed {vvar vdso fa D tidOf main F entryPC AtLaunch} :
    type_of% (card_v1C'_launched (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F) (entryPC := entryPC) (AtLaunch := AtLaunch)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)) :=
  card_v1C'_launched (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F) (entryPC := entryPC) (AtLaunch := AtLaunch)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
#print axioms card_v1C'_launched_closed
end Frame

end CertiFFI.Generic.Card.LessThanBitClose
