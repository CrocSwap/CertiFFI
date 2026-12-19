/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ProfileAtomic
public import CertiFFI.Card.Execution.Release.Export.ProfileOrdered

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Profile
set_option autoImplicit false

def formsProfileFamilies : List Form := formsAtomic ++ formsExclusive ++ formsOrdered

theorem checkedProfileFamilies [IsaWitness.ModelIface.ModelFacts.ForArch] :
    CheckedProfile fullInventory formsProfileFamilies :=
  CheckedProfile.append (CheckedProfile.append checkedAtomic checkedExclusive) checkedOrdered

theorem formsProfileFamilies_length : formsProfileFamilies.length = 73 := by rfl

end CertiFFI.Card.Execution.Release.Export.Profile
