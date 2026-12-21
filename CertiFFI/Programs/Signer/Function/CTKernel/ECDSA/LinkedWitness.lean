/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntrySymbols
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked

/-! Match all ten unit-relative entry points to offsets in the deployed text. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open CertiFFI.Programs.Signer.Function.Card.CTKernel

theorem placements :
    innerUnit + Gen.CtEcdsaSignInner.entry = BitVec.ofNat 64 Symbols.ctEcdsaSignInnerOff ∧
    scalarUnit + Gen.CtScFromBytes.entry = BitVec.ofNat 64 Symbols.ctScFromBytesOff ∧
    scalarUnit + Gen.CtScIsZero.entry = BitVec.ofNat 64 Symbols.ctScIsZeroOff ∧
    shaUnit + Gen.CtRfc6979Init.entry = BitVec.ofNat 64 Symbols.ctRfc6979InitOff ∧
    shaUnit + Gen.CtRfc6979Next.entry = BitVec.ofNat 64 Symbols.ctRfc6979NextOff ∧
    innerUnit + Gen.CtEcdsaAttempt.entry = BitVec.ofNat 64 Symbols.ctEcdsaAttemptOff ∧
    innerUnit + Gen.CtEcdsaVerifyKey.entry = BitVec.ofNat 64 Symbols.ctEcdsaVerifyKeyOff ∧
    scalarUnit + Gen.CtScToBytes.entry = BitVec.ofNat 64 Symbols.ctScToBytesOff ∧
    shaUnit + Gen.CtHmacSha256.entry = BitVec.ofNat 64 Symbols.ctHmacSha256Off ∧
    shaUnit + Gen.CtSha256Compress.entry = BitVec.ofNat 64 Symbols.ctSha256CompressOff := by
  decide +kernel

theorem fromSymbol {a : CtSignArgs} {unit entry : BitVec 64} {off count : Nat}
    {words : Nat → BitVec 32} (h : ImageSymbol witnessLayout witnessImage off count words)
    (loc : unit + entry = BitVec.ofNat 64 off) :
    mapped (imageEnv witnessLayout a witnessImage) witnessLayout.textBase unit entry count words :=
  h.code (base := witnessLayout.textBase + unit) (entry := entry)
    (by rw [BitVec.add_assoc,loc])

theorem witnessCode {a : CtSignArgs} (dis : CtSignDisjoint witnessLayout a) :
    Image (imageEnv witnessLayout a witnessImage) witnessLayout.textBase := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := placements
  exact ⟨imageEnv_safe dis,imageEnv_det dis,
    fromSymbol Symbols.ctEcdsaSignInner h0,
    fromSymbol Symbols.ctScFromBytes h1,
    fromSymbol Symbols.ctScIsZero h2,
    fromSymbol Symbols.ctRfc6979Init h3,
    fromSymbol Symbols.ctRfc6979Next h4,
    fromSymbol Symbols.ctEcdsaAttempt h5,
    fromSymbol Symbols.ctEcdsaVerifyKey h6,
    fromSymbol Symbols.ctScToBytes h7,
    fromSymbol Symbols.ctHmacSha256 h8,
    fromSymbol Symbols.ctSha256Compress h9⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
