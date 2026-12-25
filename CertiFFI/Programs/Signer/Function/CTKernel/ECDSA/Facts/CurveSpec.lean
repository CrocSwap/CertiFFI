/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Proved

/-! The specification of ECDSA signing on secp256k1, with no mathematical fact left to assume. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
set_option autoImplicit false

/-- `Secp.spec`, applied to four of the five proofs in `Proved.lean`; it does not take `fermatP`. It takes these proofs only
because the group of curve points is built from them: `closed` and `assoc` are fields of the group law, and `coprimeP` gives the
inverses in the field. They change no value: see `spec_eq`. The constants are in `curve_constants`. What a signature must
satisfy is in `Secp.lean` (`attemptValid`, `verifyKeyOk`, `verifySound`). -/
def curveSpec : EcdsaSpec := Secp.spec coprimeP closed assoc verifyKeySound

/-- Whatever proofs of these facts a theorem was given, it speaks about this one specification. True by proof
irrelevance: two proofs of one proposition are equal by definition. -/
theorem spec_eq (hp : Secp.CoprimeP) (cl : Secp.Closed hp) (ha : Secp.Assoc hp) (hs : Secp.VerifyKeySound hp cl ha) :
    Secp.spec hp cl ha hs = curveSpec := rfl

/-- The constants behind `curveSpec`, as numbers. They are those of secp256k1 (SEC 2, section 2.4.1): the prime p of the
field, the order n of the base point, the equation y² = x³ + 7 (mod p), and the base point G. That p and n are prime is
proved in `Primes.lean`, and that n times G is the point at infinity in `Order.lean`. -/
theorem curve_constants :
    EC.Secp256k1Table.secpP = 2 ^ 256 - 2 ^ 32 - 977 ∧
    Secp.n = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141 ∧
    (∀ x y : EC.Fp, Secp.OnCurve (.pt x y) ↔
      y.val ^ 2 % EC.Secp256k1Table.secpP = (x.val ^ 3 + 7) % EC.Secp256k1Table.secpP) ∧
    ∃ x y : EC.Fp, Secp.embed Secp.G = .pt x y ∧
      x.val = 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798 ∧
      y.val = 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8 :=
  ⟨by decide +kernel, Order.n_eq, fun _ _ => Iff.rfl, _, _, Order.embedG, by decide +kernel, by decide +kernel⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts
end
