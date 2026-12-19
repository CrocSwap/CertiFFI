/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Proof.Entry
set_option autoImplicit false

/-- Specialize the inventory retry coverage to each fetched word after descriptor update. -/
theorem witnessedRetry_of_inventory {inv : InventoryWitnesses}
    (retryWitnessed : ∀ (w : BitVec 32) (f0 f : Form), classifyForm w = some f0 →
      classifyFormAbove f0.seeIndex w = some f → (inv f).isSome)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : WitnessedRetry inv s c acc :=
  fun alt _ pa _ _ _ _ =>
    retryWitnessed (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa)

end CertiFFI.Card.Execution.Proof.Entry
