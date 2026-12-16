/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Spec.Source
/-!
# The `lessThanBit` spec interface (Phase C lane 2, D1715)

`Words.toNat`: the value of four little-endian 64-bit words, `w0 + 2^64 w1 + 2^128 w2 + 2^192 w3`
(the source's `Words` docstring: "Four little-endian 64-bit words"). The theorems are in
`Spec.Proofs`: `lessThanBit a b = if a.toNat < b.toNat then 1 else 0`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Spec
namespace Secp256k1.Words

/-- The 256-bit value of `a`: limb `w0` is least significant. -/
def toNat (a : Words) : Nat :=
  a.w0.toNat + 2 ^ 64 * a.w1.toNat + 2 ^ 128 * a.w2.toNat + 2 ^ 192 * a.w3.toNat

end Secp256k1.Words
end CertiFFI.Programs.Signer.Spec
end
