/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
public import CertiFFI.Card.Rules.Release.Export.SvebCanon
public import CertiFFI.Card.Execution.Release.Export.Retry
public import IsaWitness.Release.MissingSysStep
public import IsaWitness.Release.S3V2Wiring
public import IsaWitness.Release.Export.SveV1.Step
/-!
# IsaWitness.Release.Export.SveV1Closed

The closed instance a program card is stated at (R7a, boss 21:51Z): the base instance `I0`
(`Forms.Export.instance` at `CensusEncQV2` / `FormInventory.quiet`, so `I0.data = Forms.Export.data`)
and one named, closed term per typeclass premise of the card statement (`card_v1C`): the
`ModelFacts` / `ArchFacts` / `Step` / `S3V2Top` facts, each resolved here from the global
instances and the release suppliers (`missingSysStep_inst`, `FormInventory.formsOpen`,
`SveV1.stepSupplier`, `s3V2Leaves_of_remaining`, `s3V2Facts_of_remaining` at
`FormInventory.fullInstance` via `SvebCanon.canon_eq_full`).

A card closes its statement by naming these terms (one export) instead of the ~70 instance
constants the resolution would otherwise put into its proof term. Nothing here is a premise:
every term is a closed proof (std3) or, for `I0`, a closed definition.

Non-vacuity: `canon I0 = FormInventory.fullInventory` (`SvebCanon.canon_eq_full`, used by
`s3V2Top_Facts`), the inventory `CycleKeepsUserSplitPLWitness.witness` (M1a non-vacuity) is
stated at, so closing a card at `I0` keeps that witness.
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.SveV1Closed
set_option autoImplicit false

attribute [local instance] IsaWitness.Release.missingSysStep_inst
  IsaWitness.Release.Export.FormInventory.formsOpen
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := IsaWitness.Release.s3V2Leaves_of_remaining

/-- The base instance a card is stated at (`I0.data = Forms.Export.data`). -/
abbrev I0 := IsaWitness.Forms.Export.instance (Q := @IsaWitness.Std.Cycle.Proof.CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet)

/-- `I0` is the export instance (the card's `hI`). -/
theorem hI0 : I0.data = IsaWitness.Forms.Export.data := rfl

/-- The closed `MissingSysValid` instance at `CensusEncQV2` / `FormInventory.quiet`. -/
theorem missingSysValid :
    IsaWitness.Forms.Export.Inventory.MissingSysValid (Q :=
      @IsaWitness.Std.Cycle.Proof.CensusEncQV2)
      (V := IsaWitness.Release.Export.FormInventory.quiet) :=
  inferInstance

/-- The closed `S3V2Top.Facts` instance at `I0`'s canonical inventory (= `fullInventory`). -/
theorem s3V2Top_Facts :
    IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I0 rfl) := by
  rw [CertiFFI.Card.Rules.Release.Export.SvebM1b.canon_eq_full I0 rfl]
  exact IsaWitness.Release.s3V2Facts_of_remaining
    IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-- The closed `ModelIface.ModelFacts.ForArch` instance. -/
theorem modelFacts_ForArch : IsaWitness.ModelIface.ModelFacts.ForArch := inferInstance

/-- The closed `ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts` instance. -/
theorem modelFacts_Kit_Memory_Security :
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts` instance. -/
theorem arch_ArchFacts_Translate :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts` instance. -/
theorem arch_ArchFacts_Translate_PropsWalk :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts` instance. -/
theorem arch_ArchFacts_Fetch_FetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts := inferInstance

/-- The closed `ModelIface.Step.S3ExecSet.Facts` instance. -/
theorem step_S3ExecSet : IsaWitness.ModelIface.Step.S3ExecSet.Facts := inferInstance

/-- The closed `ModelIface.Step.S3ExecChain.Facts` instance. -/
theorem step_S3ExecChain : IsaWitness.ModelIface.Step.S3ExecChain.Facts := inferInstance

/-- The closed `ModelIface.Step.S3MemHelpers.Facts` instance. -/
theorem step_S3MemHelpers : IsaWitness.ModelIface.Step.S3MemHelpers.Facts := inferInstance

/-- The closed `ModelIface.Arch.S3Fetch.Facts` instance. -/
theorem arch_S3Fetch : IsaWitness.ModelIface.Arch.S3Fetch.Facts := inferInstance

/-- The closed `ModelIface.ModelFacts.Add.PairReads.Facts` instance. -/
theorem modelFacts_Add_PairReads :
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts` instance. -/
theorem arch_ArchFacts_Translate_L2_TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts` instance. -/
theorem arch_ArchFacts_Translate_L2_TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts` instance. -/
theorem arch_ArchFacts_Translate_L2_TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts` instance. -/
theorem arch_ArchFacts_Translate_WpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts` instance. -/
theorem arch_ArchFacts_Translate_L2_Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts` instance. -/
theorem arch_ArchFacts_Translate_L2_Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts` instance. -/
theorem arch_ArchFacts_Translate_L2_AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts` instance. -/
theorem arch_ArchFacts_Translate_L2_Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts` instance. -/
theorem arch_ArchFacts_Translate_L2_S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts` instance. -/
theorem arch_ArchFacts_Translate_L2_Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts` instance. -/
theorem arch_ArchFacts_Fetch_FetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts` instance. -/
theorem arch_ArchFacts_Fetch_FetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts := inferInstance

/-- The closed `Cycle.Proof.S3V2Top.Leaves` instance. -/
theorem s3V2Top_Leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts` instance. -/
theorem arch_ArchFacts_Exception_RestoreAlg :
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts` instance. -/
theorem arch_ArchFacts_Exception_RestoreCompose :
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts` instance. -/
theorem arch_ArchFacts_Exception_RestoreComposeMono :
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts :=
  inferInstance

/-- The closed `ModelIface.ModelFacts.Model.EndOfDecode.Facts` instance. -/
theorem modelFacts_Model_EndOfDecode :
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts` instance. -/
theorem arch_ArchFacts_Debug_Off_Pmu :
    IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts := inferInstance

/-- The closed `ModelIface.Step.UserEndFrame.Facts` instance. -/
theorem step_UserEndFrame : IsaWitness.ModelIface.Step.UserEndFrame.Facts := inferInstance

/-- The closed `ModelIface.ModelFacts.Model.LocFrame.Restore.Facts` instance. -/
theorem modelFacts_Model_LocFrame_Restore :
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts := inferInstance

/-- The closed `ModelIface.Step.S3Undef.Facts` instance. -/
theorem step_S3Undef : IsaWitness.ModelIface.Step.S3Undef.Facts := inferInstance

/-- The closed `ModelIface.Arch.S3ProfileOff.Facts` instance. -/
theorem arch_S3ProfileOff : IsaWitness.ModelIface.Arch.S3ProfileOff.Facts := inferInstance

/-- The closed `ModelIface.Arch.S3Interrupt.Facts` instance. -/
theorem arch_S3Interrupt : IsaWitness.ModelIface.Arch.S3Interrupt.Facts := inferInstance

/-- The closed `ModelIface.Step.S3SyncEnd.Facts` instance. -/
theorem step_S3SyncEnd : IsaWitness.ModelIface.Step.S3SyncEnd.Facts := inferInstance

/-- The closed `ModelIface.Step.StepFacts` instance. -/
theorem step_StepFacts : IsaWitness.ModelIface.Step.StepFacts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts` instance. -/
theorem arch_ArchFacts_Debug_Config :
    IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1` instance. -/
theorem arch_ArchFacts_Exception_AbortHandoff_Part1 :
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1 :=
  inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts` instance. -/
theorem arch_ArchFacts_Exception_EntryCatchRuns :
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts` instance. -/
theorem arch_ArchFacts_Exception_EntryIesbObserved :
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts := inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts`
    instance. -/
theorem arch_ArchFacts_Exception_EntryInterruptRoutes :
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts :=
  inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts` instance. -/
theorem arch_ArchFacts_Exception_IntHookEl0 :
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts := inferInstance

/-- The closed `ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open` instance. -/
theorem arch_Fetch_Receipt_Lo32_Open :
    IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open := inferInstance

/-- The closed `ModelIface.ModelFacts.Model.Regime.Facts` instance (the frame card, `card_v1C'`;
sve-c 00:28Z). -/
theorem modelFacts_Model_Regime : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts :=
  inferInstance

/-- The closed `ModelIface.ModelFacts.Model.SimdAccess.Facts` instance (the frame card). -/
theorem modelFacts_Model_SimdAccess : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts :=
  inferInstance

/-- The closed `ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts` instance (the
frame card; resolved from `ForArch`). -/
theorem arch_ArchFacts_Open_Translate_IgpCongr :
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts := inferInstance

end CertiFFI.Card.Rules.Release.Export.SveV1Closed
