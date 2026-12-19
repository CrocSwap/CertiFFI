/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessPage

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

/-- The code page's bytes `[m, m + n)` as a little-endian number. -/
def pageNat (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.pageByte m).toNat + 256 * pageNat (m + 1) n

/-- The witness state's saved LR at VA `8` (a seal offset `sealOff` gives it at `addr base sealOff`). -/
abbrev ltbSealLR : BitVec 64 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
