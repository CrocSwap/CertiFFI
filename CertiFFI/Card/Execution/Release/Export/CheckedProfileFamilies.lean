/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CheckedProfileFamilies
public import IsaWitness.Release.Export.ProfileAtomic
public import IsaWitness.Release.Export.ProfileOrdered

open IsaWitness.Release.Export.Profile (formsProfileFamilies)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Profile
set_option autoImplicit false

theorem formsProfileFamilies_length : formsProfileFamilies.length = 73 := by rfl

end CertiFFI.Card.Execution.Release.Export.Profile
