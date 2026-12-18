/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.InstructionData.AddressRelative.Data

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The ADR/ADRP write: `X[Rd] := value page o` (from `_PC`). -/
def addrRelW (page : Bool) (o : Forms.AddressRelative.Operands) (r : Regs) : Regs :=
  Forms.AddSubShift.writeX64 o.Rd (Forms.AddressRelative.value page o r) r

/-- The 4 KiB page of `a`: its low 12 bits cleared. -/
def pageOf (a : BitVec 64) : BitVec 64 := BitVec.updateSubrange a 11 0 0#12

end CertiFFI.Card.Rules.Release.Export.KitL1
