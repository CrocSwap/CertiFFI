/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.SveV1ClosedDefs
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.SvebCanon
public import CertiFFI.Card.Execution.Release.Export.Retry
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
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
open IsaWitness.Release.Export.SveV1Closed (I0)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.SveV1Closed
set_option autoImplicit false

attribute [local instance] IsaWitness.Release.missingSysStep_inst
  IsaWitness.Release.Export.FormInventory.formsOpen

/-- `I0` is the export instance (the card's `hI`). -/
theorem hI0 : I0.data = IsaWitness.Forms.Export.data := rfl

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

end CertiFFI.Card.Rules.Release.Export.SveV1Closed
