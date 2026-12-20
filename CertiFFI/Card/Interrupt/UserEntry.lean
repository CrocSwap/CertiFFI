/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
public import IsaWitness.ModelIface.Arch.Export.UserEntryVlow

/-! The user-entry flag and vector-low facts, stated at the card layer so that runtime
modules use them as local instances without importing IsaWitness. -/
@[expose] public section
namespace CertiFFI.Card.Interrupt

theorem userEntryFlags [IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.UserEntryFlags.Facts := inferInstance

theorem userEntryVlow [IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.UserEntryVlow.Facts := inferInstance

end CertiFFI.Card.Interrupt
end
