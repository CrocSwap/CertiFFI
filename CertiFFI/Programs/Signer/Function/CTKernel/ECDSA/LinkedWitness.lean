/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Load
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeCmov
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeNorm
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeIsZero
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeAdd
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeSub
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeNeg
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeMul
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeSqr
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeSqrN
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeInv
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeFromBytes
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtFeToBytes
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScCmov
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScIsZero
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScIsCanonical
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScIsHigh
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScNeg
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScAdd
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScMul
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScSqrN
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScInv
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScFromBytes
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtScToBytes
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtGeCmov
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtGejCmov
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtTableSelect
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtGejDouble
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtGejAddGe
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtGejAdd
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcmultGen
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcmult
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtGejToAffine
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtSha256Compress
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtHmacSha256
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtRfc6979Init
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtRfc6979Next
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcdsaAttempt
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcdsaVerifyKey
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcdsaSignInner
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcdsaSignEnvelope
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

variable [Load]

theorem fromSymbol {a : CtSignArgs} {unit entry : BitVec 64} {off count : Nat}
    {words : Nat → BitVec 32} (h : ImageSymbol witnessLayout witnessImage off count words)
    (loc : unit + entry = BitVec.ofNat 64 off) :
    mapped (imageEnv Load.layout a witnessImage) Load.layout.textBase unit entry count words :=
  (Load.symbol h).code (base := Load.layout.textBase + unit) (entry := entry)
    (by rw [BitVec.add_assoc,loc])

theorem witnessCode {a : CtSignArgs} (dis : CtSignDisjoint Load.layout a) :
    Image (imageEnv Load.layout a witnessImage) Load.layout.textBase := by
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
