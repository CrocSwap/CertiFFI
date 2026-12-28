/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.BttKeepWitness
public import CertiFFI.Card.Tests.State.CardW11

/-!
# Joint non-vacuity of `BttKeep.userCycle_bttKeep` (reviewer-3 W1, Doug D2049 item 3)

At the concrete W11 start `st`, every hypothesis of `userCycle_bttKeep` holds together: the
bundle (`bttBundle_witness`) and a user cycle (`CardW11.userCycle_w11`). So its conclusion is
reached at a real cycle.
-/

open IsaWitness.Release.Export.BttKeep (BttBundle)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CardW11
namespace CertiFFI.Card.Rules.Release.Export.BttKeep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false

/-- **Joint witness (W1)**: at `W11.st` the bundle holds and a user cycle exists. -/
theorem bttKeep_joint_witness (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ t, BttBundle real IsaWitness.Release.Export.FormInventory.fullInventory (seeReset st) ∧
      UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory st t := by
  obtain ⟨t, h⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 real
  exact ⟨t, bttBundle_witness real, h⟩

end CertiFFI.Card.Rules.Release.Export.BttKeep
