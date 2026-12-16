/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBitCite
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLWitness
public import IsaWitness.Release.Export.SvebCanon
public import IsaWitness.Release.Export.L6Retry
/-!
# CertiFFI.Generic.Card.LessThanBitClose (R7a closing corollary, REHEARSAL — not for landing)

`card_v1C` with every typeclass premise instantiated by a named term or a global instance, at the
full instance (`L6Retry.fullInstance`, canon = fullInventory). Elaboration reports any premise with
no closed instance (the R7a gap list); `#print axioms` checks the result is std3.
-/
@[expose] public noncomputable section
namespace CertiFFI.Generic.Card.LessThanBitClose
open CertiFFI.Generic.Card.LessThanBit
set_option autoImplicit false

attribute [local instance] IsaWitness.Release.missingSysStep_inst IsaWitness.Release.Export.L6Retry.formsOpen
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := IsaWitness.Release.s3V2Leaves_of_remaining

/-- The base instance the card is stated at (`I.data = Forms.Export.data`). -/
abbrev I0 := IsaWitness.Forms.Export.instance (Q := @IsaWitness.Std.Cycle.Proof.CensusEncQV2)
  (V := IsaWitness.Release.Export.L6Retry.quiet)

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I0 rfl) := by
  rw [IsaWitness.Release.Export.SvebM1b.canon_eq_full I0 rfl]
  exact IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.L6Retry.fullInstance rfl

set_option linter.defProp false in
/-- `card_v1C` closed over its typeclass premises (R7a). -/
def card_v1C_closed (real : Type) [Sail.SailReal real] [Sail.SailReal.Laws real] :=
  card_v1C (I := I0) (hI := rfl) (real := real)

#print axioms card_v1C_closed
