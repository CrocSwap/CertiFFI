/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.Speculative

@[expose] public noncomputable section
namespace CertiFFI.Grades.Witnesses
set_option autoImplicit false

/-- Structural SLS checker: every `RET` (`0xd65f03c0`) must be immediately
    followed by `SB` (`0xd50330ff`). -/
def checkSlsImg : CodeImage → Bool
  | [] => true
  | [(_, w)] => w != 0xd65f03c0#32
  | (_, w₁) :: rest@((_, w₂) :: _) =>
    (w₁ != 0xd65f03c0#32 || w₂ == 0xd50330ff#32) && checkSlsImg rest

def slsCheck : SpecVariantCheck :=
  { variant := .sls, decidedOk := checkSlsImg, hwBacked := fun _ => false }

end CertiFFI.Grades.Witnesses
