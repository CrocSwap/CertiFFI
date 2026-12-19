/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Regs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Entry
open ArmFull
set_option autoImplicit false

/-- The limb `a` at `stK k`. -/
def limbA (k : Bool) : BitVec 64 := if k then 1#64 else 0#64

/-- The limb `b` at `stK k`. -/
def limbB (k : Bool) : BitVec 64 := if k then 0#64 else 1#64

/-- The walk baseline for the witness pair (rev 4): `stK`'s registers, the same for both `k`. -/
noncomputable def r0K : Regs := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regsK

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Entry
