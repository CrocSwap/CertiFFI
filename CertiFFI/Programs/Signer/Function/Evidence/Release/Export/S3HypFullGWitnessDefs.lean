/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0View
public import CertiFFI.Card.Tests.State.S3RebuildStartW11
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGWitness
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (pageByte)
open IsaWitness.Forms.Impl IsaWitness.Std.Cycle.Proof

/-- A sub-inventory of `fullInventory` that agrees with it outside the LS64 forms: `fullInventory`
itself, and the card's `Words.invNoLs64` (CertiFFI), via `invNoLs64_sub` and `invNoLs64_of_full`.
-/
def CardInv (inv : InventoryWitnesses) : Prop :=
  (∀ f, f ∉ ls64Forms → inv f = IsaWitness.Release.Export.FormInventory.fullInventory f) ∧
    ∀ f w, inv f = some w → IsaWitness.Release.Export.FormInventory.fullInventory f = some w

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGWitness
