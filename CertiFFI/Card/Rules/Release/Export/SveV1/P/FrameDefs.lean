/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1

set_option autoImplicit false

def SameFlags (s z : State) : Prop :=
  z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
  z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V

end CertiFFI.Card.Rules.Std.SveV1
