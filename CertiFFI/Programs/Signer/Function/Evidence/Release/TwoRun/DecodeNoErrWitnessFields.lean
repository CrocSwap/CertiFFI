/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Forms.InstructionFields

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open IsaWitness.Forms
set_option autoImplicit false

/-- The card's `ORN X12, X8, X9`. -/
def ornX : Impl.Forms.LogicalShift.Orn.Fields :=
  { sf := 1#1, shift := 0#2, Rm := 9#5, imm6 := 0#6, Rn := 8#5, Rd := 12#5 }

/-- The card's `LSR X0, X8, #63` (`UBFM X0, X8, #63, #63`). -/
def ubfmX : Impl.Forms.MaskImmediate.Fields :=
  { sf := 1#1, N := 1#1, immr := 63#6, imms := 63#6, Rn := 8#5, Rd := 0#5 }

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
