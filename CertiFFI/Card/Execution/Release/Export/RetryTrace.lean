/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Retry
public import IsaWitness.ModelIface.Step.Export.EmptyEventDelta

/-! # User L2 (M10) The SEE prefix is empty in the V3 data trace. -/

open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- No primitive call has contributed a data event when execution raises SEE. -/
public theorem seeRaised_noDataV3 {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypG fullInventory inv s c acc) {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases)
    {x r : State} {e : exception}
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true) :
    EventsPrefixZva x r ∧ NoSveDataZva x r ∧ dataVATraceV3 (eventDelta x r) = [] := by
  exact IsaWitness.ModelIface.Step.Export.EmptyEventDelta.emptyDelta
    (seeRaised_events H (d := d) hc hrun see)

end CertiFFI.Card.Execution.Release.Export.Retry
