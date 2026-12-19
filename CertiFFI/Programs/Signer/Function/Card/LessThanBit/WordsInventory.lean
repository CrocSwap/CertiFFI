/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.FormInventory

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.Words
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- `fullInventory` without the four LS64 forms: the card's inventory (LS64 route B). -/
noncomputable def invNoLs64 : InventoryWitnesses := fun f =>
  if f ∈ ls64Forms then none else IsaWitness.Release.Export.FormInventory.fullInventory f

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.Words
