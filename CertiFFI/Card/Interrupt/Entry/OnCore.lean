/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.MachineProfile

@[expose] public section
namespace CertiFFI.Card.Interrupt.Entry
open OSWitness.Machine IsaWitness.Chip
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The core and the program entry describe one register file. -/
def OnCore (s : State) : Prop := ∃ i : Fin 20, CoreMatches (GB10.core i) s.regs

end CertiFFI.Card.Interrupt.Entry
end
