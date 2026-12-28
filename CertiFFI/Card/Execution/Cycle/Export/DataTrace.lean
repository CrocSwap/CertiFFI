/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.DataTrace
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FlatStoreRanges

open IsaWitness.Release.Export.Assumptions (UserDataTraceFacts)
open IsaWitness.Release.Export.Assumptions.UserDataTraceFacts (flatAccess_disjoint)
namespace CertiFFI.Card.Execution.Cycle.Export.DataTrace
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle IsaWitness.Std.Leak IsaWitness.Release.Export.Assumptions

/-- Disjoint virtual addresses have distinct write targets on an injective map. -/
public theorem userDataTraceFacts (canon : InventoryWitnesses) : UserDataTraceFacts canon where
  flatAccess_disjoint inj mem₁ mem₂ h₁ h₂ ne eq := by
    subst eq
    exact ne (inj _ _ _ mem₁ mem₂ h₁ h₂)

end CertiFFI.Card.Execution.Cycle.Export.DataTrace

namespace CertiFFI.Card.Execution.Cycle.Export.DataTrace
open IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model

public theorem noSveDataEventsV2_append (xs ys : List Event) :
    NoSveDataEventsV2 (xs ++ ys) ↔ NoSveDataEventsV2 xs ∧ NoSveDataEventsV2 ys := by
  simp only [NoSveDataEventsV2, List.forall_mem_append]

end CertiFFI.Card.Execution.Cycle.Export.DataTrace
