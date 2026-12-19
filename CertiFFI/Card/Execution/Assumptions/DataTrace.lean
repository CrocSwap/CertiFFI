/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserDataTraceV2

@[expose] public noncomputable section

namespace CertiFFI.Card.Execution.Assumptions
open IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
set_option autoImplicit false

/-- [F] Lane L4 (`M4`, A46) V3DataTrace contract. -/
class UserDataTraceFacts (canon : InventoryWitnesses) : Prop where
  flatAccess_disjoint : ∀ {s : State} {va1 va2 : BitVec 64} {pa1 pa2 : Nat},
    ∀ {P : BitVec 64 → Prop}, El0PAInjOn s P → P va1 → P va2 →
    el0WritePA? s va1 = some pa1 → el0WritePA? s va2 = some pa2 →
    va1 ≠ va2 → pa1 ≠ pa2

end CertiFFI.Card.Execution.Assumptions
