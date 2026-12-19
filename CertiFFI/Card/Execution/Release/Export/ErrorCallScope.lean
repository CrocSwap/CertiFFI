/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultCases
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
public section
namespace CertiFFI.Card.Execution.Release.Export.Faults

theorem ErrorCallQ.scope {α : Type} {a : Call α} {u : State} (h : ErrorCallQ u a) :
    WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u a :=
  h.2.1 (noDefect_of_callScope u a h.1.1.1)

end CertiFFI.Card.Execution.Release.Export.Faults
end
