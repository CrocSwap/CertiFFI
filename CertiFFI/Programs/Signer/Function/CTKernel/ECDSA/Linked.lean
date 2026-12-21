/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CallOffset
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelope
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignInner
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScFromBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZero
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtRfc6979Init
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtRfc6979Next
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaAttempt
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaVerifyKey
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtSha256Compress

/-! Recover object offsets from the first linked BL into each unit.
Check each remaining destination under the same relocation. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def offset (unit entry : BitVec 64) (i : Nat) :=
  unit + entry + BitVec.ofNat 64 (4 * i)

def innerUnit := callOffset (offset 0 Gen.CtEcdsaSignEnvelope.entry 7)
  (Gen.CtEcdsaSignEnvelope.words 7) - Gen.CtEcdsaSignInner.entry

def scalarUnit := callOffset (offset innerUnit Gen.CtEcdsaSignInner.entry 13)
  (Gen.CtEcdsaSignInner.words 13) - Gen.CtScFromBytes.entry

def shaUnit := callOffset (offset innerUnit Gen.CtEcdsaSignInner.entry 26)
  (Gen.CtEcdsaSignInner.words 26) - Gen.CtRfc6979Init.entry

def calls : List (BitVec 64 × BitVec 64 × BitVec 32) :=
  [(offset innerUnit Gen.CtEcdsaSignInner.entry 13, offset scalarUnit Gen.CtScFromBytes.entry 0, Gen.CtEcdsaSignInner.words 13),
   (offset innerUnit Gen.CtEcdsaSignInner.entry 17, offset scalarUnit Gen.CtScIsZero.entry 0, Gen.CtEcdsaSignInner.words 17),
   (offset innerUnit Gen.CtEcdsaSignInner.entry 26, offset shaUnit Gen.CtRfc6979Init.entry 0, Gen.CtEcdsaSignInner.words 26),
   (offset innerUnit Gen.CtEcdsaSignInner.entry 30, offset shaUnit Gen.CtRfc6979Next.entry 0, Gen.CtEcdsaSignInner.words 30),
   (offset innerUnit Gen.CtEcdsaSignInner.entry 35, offset innerUnit Gen.CtEcdsaAttempt.entry 0, Gen.CtEcdsaSignInner.words 35),
   (offset innerUnit Gen.CtEcdsaSignInner.entry 113, offset innerUnit Gen.CtEcdsaVerifyKey.entry 0, Gen.CtEcdsaSignInner.words 113),
   (offset shaUnit Gen.CtRfc6979Init.entry 12, offset scalarUnit Gen.CtScFromBytes.entry 0, Gen.CtRfc6979Init.words 12),
   (offset shaUnit Gen.CtRfc6979Init.entry 16, offset scalarUnit Gen.CtScToBytes.entry 0, Gen.CtRfc6979Init.words 16),
   (offset shaUnit Gen.CtRfc6979Init.entry 57, offset shaUnit Gen.CtHmacSha256.entry 0, Gen.CtRfc6979Init.words 57),
   (offset shaUnit Gen.CtRfc6979Init.entry 63, offset shaUnit Gen.CtHmacSha256.entry 0, Gen.CtRfc6979Init.words 63),
   (offset shaUnit Gen.CtRfc6979Init.entry 75, offset shaUnit Gen.CtHmacSha256.entry 0, Gen.CtRfc6979Init.words 75),
   (offset shaUnit Gen.CtRfc6979Init.entry 80, offset shaUnit Gen.CtHmacSha256.entry 0, Gen.CtRfc6979Init.words 80),
   (offset shaUnit Gen.CtRfc6979Next.entry 21, offset shaUnit Gen.CtHmacSha256.entry 0, Gen.CtRfc6979Next.words 21),
   (offset shaUnit Gen.CtRfc6979Next.entry 26, offset shaUnit Gen.CtHmacSha256.entry 0, Gen.CtRfc6979Next.words 26),
   (offset shaUnit Gen.CtRfc6979Next.entry 32, offset shaUnit Gen.CtHmacSha256.entry 0, Gen.CtRfc6979Next.words 32),
   (offset shaUnit Gen.CtHmacSha256.entry 45, offset shaUnit Gen.CtSha256Compress.entry 0, Gen.CtHmacSha256.words 45),
   (offset shaUnit Gen.CtHmacSha256.entry 52, offset shaUnit Gen.CtSha256Compress.entry 0, Gen.CtHmacSha256.words 52),
   (offset shaUnit Gen.CtHmacSha256.entry 81, offset shaUnit Gen.CtSha256Compress.entry 0, Gen.CtHmacSha256.words 81),
   (offset shaUnit Gen.CtHmacSha256.entry 120, offset shaUnit Gen.CtSha256Compress.entry 0, Gen.CtHmacSha256.words 120),
   (offset shaUnit Gen.CtHmacSha256.entry 157, offset shaUnit Gen.CtSha256Compress.entry 0, Gen.CtHmacSha256.words 157),
   (offset shaUnit Gen.CtHmacSha256.entry 183, offset shaUnit Gen.CtSha256Compress.entry 0, Gen.CtHmacSha256.words 183)]

theorem checks : calls.all (fun ⟨p,q,w⟩ => callCheck p q w) = true := by decide +kernel

def mapped (E : Env) (root unit entry : BitVec 64) (count : Nat) (words : Nat → BitVec 32) :=
  ∀ i, i < count → E.code (root + unit + entry + BitVec.ofNat 64 (4 * i)) (words i)

theorem atCall {E : Env} {root unit entry unit' entry' : BitVec 64}
    {count : Nat} {words : Nat → BitVec 32}
    (h : mapped E root unit entry count words) (i : Nat) (hi : i < count)
    (j : Nat) (hj : j < calls.length)
    (eq : calls[j] = (offset unit entry i, offset unit' entry' 0, words i)) :
    ∃ imm, Link E (root + unit + entry + BitVec.ofNat 64 (4 * i))
      (root + unit' + entry' + BitVec.ofNat 64 (4 * 0)) imm := by
  have member : (offset unit entry i, offset unit' entry' 0, words i) ∈ calls :=
    eq ▸ List.getElem_mem hj
  have row := List.all_eq_true.mp checks _ member
  have mem : E.code (root + offset unit entry i) (words i) := by
    simpa only [offset,BitVec.add_assoc] using h i hi
  have link := linkAtOffset (base := root) (pc := offset unit entry i)
    (target := offset unit' entry' 0) mem row
  simpa only [offset,BitVec.add_assoc] using link

structure Image (E : Env) (root : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  ecdsaSignInner : mapped E root innerUnit Gen.CtEcdsaSignInner.entry
    Gen.CtEcdsaSignInner.count Gen.CtEcdsaSignInner.words
  scFromBytes : mapped E root scalarUnit Gen.CtScFromBytes.entry
    Gen.CtScFromBytes.count Gen.CtScFromBytes.words
  scIsZero : mapped E root scalarUnit Gen.CtScIsZero.entry
    Gen.CtScIsZero.count Gen.CtScIsZero.words
  rfc6979Init : mapped E root shaUnit Gen.CtRfc6979Init.entry
    Gen.CtRfc6979Init.count Gen.CtRfc6979Init.words
  rfc6979Next : mapped E root shaUnit Gen.CtRfc6979Next.entry
    Gen.CtRfc6979Next.count Gen.CtRfc6979Next.words
  ecdsaAttempt : mapped E root innerUnit Gen.CtEcdsaAttempt.entry
    Gen.CtEcdsaAttempt.count Gen.CtEcdsaAttempt.words
  ecdsaVerifyKey : mapped E root innerUnit Gen.CtEcdsaVerifyKey.entry
    Gen.CtEcdsaVerifyKey.count Gen.CtEcdsaVerifyKey.words
  scToBytes : mapped E root scalarUnit Gen.CtScToBytes.entry
    Gen.CtScToBytes.count Gen.CtScToBytes.words
  hmacSha256 : mapped E root shaUnit Gen.CtHmacSha256.entry
    Gen.CtHmacSha256.count Gen.CtHmacSha256.words
  sha256Compress : mapped E root shaUnit Gen.CtSha256Compress.entry
    Gen.CtSha256Compress.count Gen.CtSha256Compress.words


end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
