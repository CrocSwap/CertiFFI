/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.Forms.Export
public import IsaWitness.Release.Export.FormOpen

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory

namespace CertiFFI.Card.Rules.Release.Export.SveV1Closed
set_option autoImplicit false

attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

/-- The base instance a card is stated at (`I0.data = Forms.Export.data`). -/
abbrev I0 := IsaWitness.Forms.Export.instance (Q := @IsaWitness.Std.Cycle.Proof.CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet)

end CertiFFI.Card.Rules.Release.Export.SveV1Closed
