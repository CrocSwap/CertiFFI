/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1ValDefs
public import IsaWitness.Forms.Export.InstructionData.Bitfield.Data

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.Forms.Impl

set_option autoImplicit false

/-- `LogicalImm.operand` from a GPR file: `Xn`/`Wn` (or the zero register) at width `n`, over
`onGpr`, the kit's one GPR-only view. -/
def operandG (n : Nat) (src : BitVec 5) (g : Vector (BitVec 64) 31) : BitVec n :=
  Forms.LogicalImm.operand n src (onGpr g)

/-- The bitfield value from a GPR file (`BFM` reads the old `Rd`). -/
def bitfieldG {n : Nat} (extend inzero : Bool) (x : Forms.MaskImmediate.Fields)
    (wmask tmask : BitVec n) (g : Vector (BitVec 64) 31) : BitVec 64 :=
  BitVec.setWidth 64
    (Forms.Bitfield.result extend inzero (operandG n x.Rd g) (operandG n x.Rn g)
      x.immr.toNat x.imms.toNat wmask tmask)

end CertiFFI.Card.Rules.Release.Export.KitL1
