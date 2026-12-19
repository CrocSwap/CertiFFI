/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionData.PairAccess

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The base register's value: `SP_EL0` for `Rn = 31`, else `X[Rn]`. -/
def baseVal (Rn : BitVec 5) (r : Regs) : BitVec 64 :=
  if Rn.toNat = 31 then r.SP_EL0 else IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn r

end CertiFFI.Card.Rules.Release.Export.KitLdpPost
