/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
/-!
# The canonical inventory's release-context facts, exported

`canon_drawsSafe` and `canon_seeClean`: every case program of the canonical inventory
(`Inventory.canon I hI`) is `DrawsSafe`, and the inventory is `CanonSeeClean`. These are the
`hDraws` and `hClean` arguments that the card kit takes. They are exported so that a consumer
(phasec) cites them instead of unfolding the inventory (C-card).
-/
@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.CanonDraws
open IsaWitness.Std IsaWitness.Cycle.Proof.S3V2.SeeRetryInv IsaWitness.ModelIface.Model
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- Every case program of the canonical inventory is `DrawsSafe`. -/
theorem canon_drawsSafe (real : Type) [SailReal real] : ∀ (f : Form) (W : FormWitness f),
    (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W →
    ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe := by
  intro f W hW cs hcs x
  unfold IsaWitness.Forms.Export.Inventory.canon IsaWitness.Forms.Api.Instance.inventory at hW
  split at hW
  · rename_i d hd; cases hW
    exact ((IsaWitness.Forms.Export.Inventory.fullInstance I hI).valid f d hd).drawsSafe_ok cs hcs
      real x
  · cases hW

/-- The canonical inventory is SEE-clean. -/
theorem canon_seeClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI) :=
  IsaWitness.Release.canonSeeClean_of_fullData (IsaWitness.Forms.Export.Inventory.fullInstance I hI)
    rfl

end CertiFFI.Card.Rules.Release.Export.CanonDraws
