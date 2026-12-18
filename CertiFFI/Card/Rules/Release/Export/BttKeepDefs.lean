/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Release.Export.FormInventory

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Rules.Release.Export.BttKeep

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

/-- The S3 bundle `btt_end` needs at a cycle start, at the card's `fullInventory`. -/
def BttBundle (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory inv s c acc ∧ CfgScope s ∧
      WitnessedRetry inv s c acc ∧ S3RunScope real @LandScopeQ357S inv s

end CertiFFI.Card.Rules.Release.Export.BttKeep
