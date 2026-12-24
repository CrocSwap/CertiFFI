/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Chip.Interface.GB10
public import CertiFFI.Card.Interrupt.Entry.CoreFacts

public section
namespace CertiFFI.Card.Interrupt.Entry
open IsaWitness.Chip IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The two absent features used in branch replay, from the rows of `claimRows`. -/
theorem branchFeatures {r : Regs} (facts : CoreFacts r) :
    featureAt r .FEAT_BRBE = false ∧ featureAt r .FEAT_GCS = false :=
  ⟨facts.get (by simp [claimRows]),facts.get (by simp [claimRows])⟩

end CertiFFI.Card.Interrupt.Entry
end
