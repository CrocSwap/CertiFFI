/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- The single-run part of an `.instr` cycle after a normal return. -/
@[expose] def CycleRest (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) :
    Prop :=
  CycleOutcome real inv s t ∧ (∀ cls, ¬ CycleExc real inv s t cls) ∧ t.regs.PSTATE.EL = 0#2

end CertiFFI.Card.Rules.Release.TwoRun
