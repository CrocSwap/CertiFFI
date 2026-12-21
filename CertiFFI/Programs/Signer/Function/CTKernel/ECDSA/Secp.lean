/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Carrier
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Drbg

/-! Pure E1 bindings for the signing kernel on the secp256k1 curve. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
open CertiFFI.Math.WeierstrassJac EC EC.Secp256k1Table
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Spec.Secp256k1
set_option autoImplicit false


def n := Words.scalarModulus.toNat
def canonical (d : Nat) := decide (0 < d ∧ d < n)
def secretValid (sk : Bytes 32) := canonical (Drbg.decode sk)

def rOf (sig : Bytes 64) := Drbg.decode ⟨sig.val.extract 0 32, by
  have := sig.property; simp [ByteArray.size_extract]; omega⟩
def sOf (sig : Bytes 64) := Drbg.decode ⟨sig.val.extract 32 64, by
  have := sig.property; simp [ByteArray.size_extract]; omega⟩

variable (hp : CoprimeP) (cl : Closed hp) (ha : Assoc hp)

def matchX (p : Point) (r : Nat) : Bool :=
  match embed p with
  | .inf => false
  | .pt x _ => x.val % n == r

def verifyKeyOk (sk msg : Bytes 32) (sig : Bytes 64) : Bool :=
  let d := Drbg.decode sk
  let z := Drbg.decode msg % n
  let r := rOf sig
  let s := sOf sig
  let m := M hp cl ha
  let q := smul m (d % n) G
  let w := (s % n) ^ (n - 2) % n
  canonical d && canonical r && canonical s && decide (s ≤ n / 2) &&
    matchX (m.add (smul m (z * w % n) G) (smul m (r % n * w % n) q)) r

-- The specification uses a genuine modular inverse witness and a nonzero public key.
def verifySound (sk msg : Bytes 32) (sig : Bytes 64) : Prop :=
  let d := Drbg.decode sk
  let z := Drbg.decode msg
  let r := rOf sig
  let s := sOf sig
  let m := M hp cl ha
  let q := smul m d G
  0 < d ∧ d < n ∧ q ≠ m.zero ∧ 0 < r ∧ r < n ∧ 0 < s ∧ s ≤ n / 2 ∧
    ∃ w : Nat, w < n ∧ s * w % n = 1 ∧
      ∃ x y : Fp, embed (m.add (smul m (w * z % n) G) (smul m (w * r % n) q)) =
        .pt x y ∧ x.val % n = r

def VerifyKeySound : Prop :=
  ∀ sk msg sig, verifyKeyOk hp cl ha sk msg sig = true → verifySound hp cl ha sk msg sig

/-- The kernel uses its fixed generator table for every context. The
payload includes the recovery id after the two big-endian scalars. -/
def attemptValid (_ctx : Bytes 200) (sk msg nonce : Bytes 32) (out : Bytes 65) : Prop :=
  let d := Drbg.decode sk
  let z := Drbg.decode msg % n
  let k := Drbg.decode nonce
  0 < d ∧ d < n ∧ 0 < k ∧ k < n ∧
    ∃ x y : Fp, embed (smul (M hp cl ha) k G) = .pt x y ∧
      let r := x.val % n
      let s := (k ^ (n - 2) % n) * ((z + r * d) % n) % n
      let high := n / 2 < s
      let lowS := if high then n - s else s
      let recovery := ((y.val % 2) ^^^ (if high then 1 else 0)) + (if n ≤ x.val then 2 else 0)
      0 < r ∧ 0 < s ∧
        out.val = ((Drbg.encode r).val ++ (Drbg.encode lowS).val).push recovery.toUInt8

def spec (hs : VerifyKeySound hp cl ha) : EcdsaSpec where
  secretValid := secretValid
  attemptValid := attemptValid hp cl ha
  verifyKeyOk := verifyKeyOk hp cl ha
  verifySound := verifySound hp cl ha
  verifyKey_sound := hs

theorem keyValid (sk : Bytes 32) (lo : 0 < Drbg.decode sk) (hi : Drbg.decode sk < n) :
    secretValid sk = true := decide_eq_true ⟨lo,hi⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
end
