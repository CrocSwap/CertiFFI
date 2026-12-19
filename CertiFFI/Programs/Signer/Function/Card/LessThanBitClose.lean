/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitCloseInstance
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitCite
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFrame
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.CallNoSee
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.ModelCallsNoSee
public import CertiFFI.Card.Rules.Release.Export.CanonDraws
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBitClose
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

section Frame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
-- the 3 named closed instances (sve-byte 9c578ba56, repin 4), preferred over the anonymous
-- `instFacts_73/74` and Internal `openIgpFacts` that resolution otherwise picks (C-card)
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- Model facts for the fixed-view frame theorem, including paths from a seal cut. -/
theorem card_viewFrame_closed {vvar vdso fa D tidOf main F} :
    type_of% (card_viewFrame (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0))
      (hDraws := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) Rat)) :=
  card_viewFrame (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0))
      (hDraws := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) Rat)

/-- **THE claim (boss 22:58Z)**: `card_v1C'` (the frame instance, `CardLtbV1F`) closed over its
typeclass premises at the SveV1Closed instance, with `inv := invNoLs64` (`hfull := rfl`), `real := Rat`
(D2045) and the five model facts discharged by their IsaWitness Export theorems (l6-prove 23:31Z).
Remaining: `D` (v1Deploy obligations, decision pending), `hFlow` (F in the low half) and `TrustV`. High-half frame OPEN (SVEB-HIGHHALF-FRAME); d8-d15 across resume not claimed. -/
theorem card_v1C'_closed {vvar vdso fa D tidOf main F} :
    type_of% (card_v1C' (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0))
      (hDraws := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) Rat)) :=
  card_v1C' (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0))
      (hDraws := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) Rat)

/-- The launch-bound Card head `card_v1C'_launched` (`CardLtbV1Launched`, premise `TrustVL`) closed
exactly as `card_v1C'_closed`: SveV1Closed instance (named closed instances), `inv := invNoLs64`,
`real := Rat`, the five model facts discharged by their IsaWitness Export theorems. The deployment
data (`D`, `F`, `entryPC`, `AtLaunch`, `base`, `lb`, `img`, `sealOff`, `hFlow`, `hTV`) stay generic: a
program instantiates them without importing IsaWitness (l6-prove 01:26Z, CardClosed). -/
theorem card_v1C'_launched_closed {vvar vdso fa D tidOf main F entryPC AtLaunch} :
    type_of% (card_v1C'_launched (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F) (entryPC := entryPC) (AtLaunch := AtLaunch)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0))
      (hDraws := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) Rat)) :=
  card_v1C'_launched (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hfull := rfl) (vvar := vvar) (vdso := vdso) (fa := fa) (D := D) (tidOf := tidOf)
      (main := main) (F := F) (entryPC := entryPC) (AtLaunch := AtLaunch)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0))
      (hDraws := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0) (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) Rat)
end Frame

end CertiFFI.Programs.Signer.Function.Card.LessThanBitClose
