/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open IsaWitness.Std IsaWitness.ModelIface.Model OSWitness.Machine OSWitness.Contract OSWitness.Standard
set_option autoImplicit false

/-- The card has returned: an EL0 state at the return address. -/
def CardReturned (ret : BitVec 64) (s : State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ s.regs._PC = ret

end CertiFFI.Card.Interrupt.Entry
