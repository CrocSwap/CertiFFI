/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.InnerContract

/-! Derive generated block coverage, return words and call sites for
the signing routine from mapped symbols. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {E : Env} {root : BitVec 64}

theorem lowWord {pc : BitVec 64} {w : BitVec 32} (safe : E.Safe)
    (code : E.code pc w) : pc.toNat < 2^55 := by
  have := safe.low pc w code
  omega

theorem coverage {count : Nat} {words : Nat → BitVec 32} {pc : Nat → BitVec 64}
    (block : List Nat) (bound : block.all (fun i => decide (i < count)) = true)
    (all : ∀ i, i < count → E.code (pc i) (words i)) :
    (∀ i ∈ block, E.code (pc i) (words i)) ∧ (∀ i < count, ∃ w, E.code (pc i) w) := by
  exact ⟨fun i hi => all i (of_decide_eq_true (List.all_eq_true.mp bound i hi)),
    fun i hi => ⟨_,all i hi⟩⟩

theorem Image.inner (t : Image E root) : ECDSA.Image E (root + innerUnit) := by
  refine ⟨t.good,t.det,?_,fun i hi => lowWord t.good (t.ecdsaSignInner i hi)⟩
  exact coverage (pc := Gen.CtEcdsaSignInnerBlocks.pcAt (root + innerUnit))
    (words := Gen.CtEcdsaSignInner.words) (count := Gen.CtEcdsaSignInner.count)
    Gen.CtEcdsaSignInnerBlocks.blockIndices (by decide +kernel) t.ecdsaSignInner

theorem Image.mac (t : Image E root) : SHA.Hmac.Image E (root + shaUnit) := by
  refine ⟨t.good,t.det,?_,fun i hi => lowWord t.good (t.hmacSha256 i hi)⟩
  exact coverage (pc := Gen.CtHmacSha256Blocks.pcAt (root + shaUnit))
    (words := Gen.CtHmacSha256.words) (count := Gen.CtHmacSha256.count)
    Gen.CtHmacSha256Blocks.blockIndices (by decide +kernel) t.hmacSha256

theorem Image.init (t : Image E root) : SHA.Init.Image E (root + shaUnit) := by
  refine ⟨t.good,t.det,?_,fun i hi => lowWord t.good (t.rfc6979Init i hi)⟩
  exact coverage (pc := Gen.CtRfc6979InitBlocks.pcAt (root + shaUnit))
    (words := Gen.CtRfc6979Init.words) (count := Gen.CtRfc6979Init.count)
    Gen.CtRfc6979InitBlocks.blockIndices (by decide +kernel) t.rfc6979Init

theorem Image.next (t : Image E root) : SHA.Next.Image E (root + shaUnit) := by
  refine ⟨t.good,t.det,?_,fun i hi => lowWord t.good (t.rfc6979Next i hi)⟩
  exact coverage (pc := Gen.CtRfc6979NextBlocks.pcAt (root + shaUnit))
    (words := Gen.CtRfc6979Next.words) (count := Gen.CtRfc6979Next.count)
    Gen.CtRfc6979NextBlocks.blockIndices (by decide +kernel) t.rfc6979Next

theorem Image.compress (t : Image E root) : SHA.Compression.Image E (root + shaUnit) :=
  ⟨t.good,t.det,t.sha256Compress,fun i hi => lowWord t.good (t.sha256Compress i hi)⟩

theorem Image.decode (t : Image E root) :
    Inner.Key.DecodeSite E (root + innerUnit) (root + scalarUnit) :=
  ⟨t.scFromBytes,lowWord t.good (t.scFromBytes 0 (by decide)),
    atCall t.ecdsaSignInner 13 (by decide) 0 (by decide) rfl⟩

theorem Image.zero (t : Image E root) :
    Inner.Key.ZeroSite E (root + innerUnit) (root + scalarUnit) :=
  ⟨t.scIsZero,lowWord t.good (t.scIsZero 0 (by decide)),
    atCall t.ecdsaSignInner 17 (by decide) 1 (by decide) rfl⟩

theorem Image.leaves (t : Image E root) :
    Inner.Key.ScalarSite E (root + shaUnit) (root + scalarUnit) :=
  ⟨t.scFromBytes,lowWord t.good (t.scFromBytes 0 (by decide)),
    atCall t.rfc6979Init 12 (by decide) 6 (by decide) rfl,
    t.scToBytes,lowWord t.good (t.scToBytes 0 (by decide)),
    atCall t.rfc6979Init 16 (by decide) 7 (by decide) rfl⟩

theorem Image.links (t : Image E root) : Inner.Links E (root + innerUnit) :=
  ⟨atCall t.ecdsaSignInner 35 (by decide) 4 (by decide) rfl,
   t.ecdsaAttempt 0 (by decide),lowWord t.good (t.ecdsaAttempt 0 (by decide)),
   t.ecdsaAttempt 119 (by decide),
   atCall t.ecdsaSignInner 113 (by decide) 5 (by decide) rfl,
   t.ecdsaVerifyKey 0 (by decide),lowWord t.good (t.ecdsaVerifyKey 0 (by decide)),
   t.ecdsaVerifyKey 100 (by decide)⟩

theorem Image.toInit (t : Image E root) :
    ∃ imm, Link E (Gen.CtEcdsaSignInnerBlocks.pcAt (root + innerUnit) 26)
      (Gen.CtRfc6979InitBlocks.pcAt (root + shaUnit) 0) imm :=
  atCall t.ecdsaSignInner 26 (by decide) 2 (by decide) rfl

theorem Image.toNext (t : Image E root) :
    ∃ imm, Link E (Gen.CtEcdsaSignInnerBlocks.pcAt (root + innerUnit) 30)
      (Gen.CtRfc6979NextBlocks.pcAt (root + shaUnit) 0) imm :=
  atCall t.ecdsaSignInner 30 (by decide) 3 (by decide) rfl

theorem Image.initCalls (t : Image E root) :
    SHA.Init.CallAt E (root + shaUnit) 57 ∧
    SHA.Init.CallAt E (root + shaUnit) 63 ∧
    SHA.Init.CallAt E (root + shaUnit) 75 ∧
    SHA.Init.CallAt E (root + shaUnit) 80 :=
  ⟨atCall t.rfc6979Init 57 (by decide) 8 (by decide) rfl,
   atCall t.rfc6979Init 63 (by decide) 9 (by decide) rfl,
   atCall t.rfc6979Init 75 (by decide) 10 (by decide) rfl,
   atCall t.rfc6979Init 80 (by decide) 11 (by decide) rfl⟩

theorem Image.nextCalls (t : Image E root) :
    SHA.Next.CallAt E (root + shaUnit) 21 ∧
    SHA.Next.CallAt E (root + shaUnit) 26 ∧
    SHA.Next.CallAt E (root + shaUnit) 32 :=
  ⟨atCall t.rfc6979Next 21 (by decide) 12 (by decide) rfl,
   atCall t.rfc6979Next 26 (by decide) 13 (by decide) rfl,
   atCall t.rfc6979Next 32 (by decide) 14 (by decide) rfl⟩

theorem Image.macCalls (t : Image E root) :
    SHA.Hmac.CallAt E (root + shaUnit) 45 ∧
    SHA.Hmac.CallAt E (root + shaUnit) 52 ∧
    SHA.Hmac.CallAt E (root + shaUnit) 81 ∧
    SHA.Hmac.CallAt E (root + shaUnit) 120 ∧
    SHA.Hmac.CallAt E (root + shaUnit) 157 ∧
    SHA.Hmac.CallAt E (root + shaUnit) 183 :=
  ⟨atCall t.hmacSha256 45 (by decide) 15 (by decide) rfl,
   atCall t.hmacSha256 52 (by decide) 16 (by decide) rfl,
   atCall t.hmacSha256 81 (by decide) 17 (by decide) rfl,
   atCall t.hmacSha256 120 (by decide) 18 (by decide) rfl,
   atCall t.hmacSha256 157 (by decide) 19 (by decide) rfl,
   atCall t.hmacSha256 183 (by decide) 20 (by decide) rfl⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
