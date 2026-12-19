/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserRoutes
public import CertiFFI.Card.Execution.Assumptions.Premises

@[expose] public noncomputable section

namespace CertiFFI.Card.Execution.Assumptions
open IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Translate
set_option autoImplicit false

/-- [F] Lane L2 (`M9 + M10 + M6 + M11`) contract. -/
class UserRoutesFacts (canon : InventoryWitnesses) : Prop where
  classifyForm_of_classify : ∀ {inv : InventoryWitnesses} {w : BitVec 32} {d : DecodedForm inv},
    classify inv w = some d → classifyForm w = some d.form
  memPremises_reachExec : ∀ {inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32},
    S3HypG canon inv s c acc → ReachExec s sF sX drawn w → Mem.Store.MemPremises sX

end CertiFFI.Card.Execution.Assumptions
