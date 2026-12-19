/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The final invariant: PC at the return address, X0 the specification's result. -/
def Final (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (t : State) : Prop :=
  t.regs._PC = g0.x30 ∧ t.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
