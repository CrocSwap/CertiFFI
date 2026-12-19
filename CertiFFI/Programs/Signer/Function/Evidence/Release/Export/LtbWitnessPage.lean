/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessWord

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
set_option autoImplicit false

/-- The code page's bytes: the card's words little-endian at offsets `0x80..0x10b`, else zero. -/
def pageByte (o : Nat) : BitVec 8 :=
  if 0x80 ≤ o ∧ o < 0x10c then (cardWord ((o - 0x80) / 4)).extractLsb' ((o - 0x80) % 4 * 8) 8
  else 0

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
