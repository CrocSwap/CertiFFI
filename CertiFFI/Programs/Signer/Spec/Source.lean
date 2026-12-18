/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# Signer source, verbatim: `Words`, `Word.borrowBit`, `Words.lessThanBit`, `Words.scalarModulus`,
# `Scalar`, `Scalar.isCanonical` (Phase C lane 2, D1715)

The signer source (`base-src`, pinned file by file below; historical: first built as `signer-1657-p2`, v1 ELF SHA-256
`07fea54d…`) is a non-`module` Lean package, so a
`module` cannot import it. The definitions the `lessThanBit` and `isCanonical` cards need are copied here VERBATIM.
Each block between `BEGIN-PIN <file> <first>-<last>` and `END-PIN` is byte-identical to those lines
of `~/fleet/sprint/rta-libuv/base-src/src/<file>`. `Spec/source-pin.py` checks this, along with the
files' SHA-256 against `SOURCE-SHA256SUMS`:
- `Secp256k1/Field.lean` `62d4c9f0…`, lines 6-12;
- `Secp256k1/Bytes.lean` `50246ed6…`, lines 49-51, 67-75 and 78;
- `Secp256k1/Scalar.lean` `1b5cb044…`, lines 7-17 (`Scalar`, with its `private mk`);
- `Secp256k1/CanonicalBits.lean` `ff0b3c8e…`, lines 28-34.

Only the enclosing `namespace` lines are added, plus one constructor outside the pins
(`Scalar.ofLimbs` and its projection lemmas, for concrete witnesses). The source's `Secp256k1`,
`Word` and `Words` namespaces sit under `CertiFFI.Programs.Signer.Spec`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Spec
namespace Secp256k1

-- BEGIN-PIN Secp256k1/Field.lean 6-12
/-- Four little-endian 64-bit words. This is a boundary representation. -/
structure Words where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving BEq, Repr
-- END-PIN

namespace Word

-- BEGIN-PIN Secp256k1/Bytes.lean 49-51
/-- Unsigned subtraction borrow, as a word bit. -/
@[inline] def borrowBit (a b : UInt64) : UInt64 :=
  (((~~~a) &&& b) ||| (((~~~a) ||| b) &&& (a-b))) >>> (63 : UInt64)
-- END-PIN

end Word

namespace Words

-- BEGIN-PIN Secp256k1/Bytes.lean 67-75
/-- Full-width unsigned comparison with fixed-address limb access. -/
@[noinline] def lessThanBit (a b : Words) : UInt64 :=
  let borrow0 := Word.borrowBit a.w0 b.w0
  let d1 := a.w1 - b.w1
  let borrow1 := (Word.borrowBit a.w1 b.w1) ||| (Word.borrowBit d1 borrow0)
  let d2 := a.w2 - b.w2
  let borrow2 := (Word.borrowBit a.w2 b.w2) ||| (Word.borrowBit d2 borrow1)
  let d3 := a.w3 - b.w3
  (Word.borrowBit a.w3 b.w3) ||| (Word.borrowBit d3 borrow2)
-- END-PIN

-- BEGIN-PIN Secp256k1/Bytes.lean 78-78
def scalarModulus : Words := ⟨0xbfd25e8cd0364141, 0xbaaedce6af48a03b, 0xfffffffffffffffe, 0xffffffffffffffff⟩
-- END-PIN

end Words
end Secp256k1
end CertiFFI.Programs.Signer.Spec
end

/- `Scalar` has a private constructor, which `deriving` refuses under `@[expose]`: its pin sits in a
plain `public section`. The pin stays byte-identical (`source-pin.py`). The projections `l0..l7` are
public regardless of `@[expose]`, and they are all the proofs use; the private `mk` only blocks
construction (so a test states `isCanonicalFlow` on limbs, not on a `Scalar`). `Scalar.isCanonical`
only projects the fields and stays exposed. -/
public section
namespace CertiFFI.Programs.Signer.Spec
namespace Secp256k1

-- BEGIN-PIN Secp256k1/Scalar.lean 7-17
structure Scalar where
  private mk ::
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  l5 : UInt64
  l6 : UInt64
  l7 : UInt64
  deriving Repr
-- END-PIN

/-- A `Scalar` from its eight limbs (sve-byte, D2049 non-vacuity; Doug/boss 00:15Z). Not signer
source: it sits outside the pinned blocks, so `source-pin.py` is unchanged, and this file is not
compiled into the signer image (built from base-src). It is the only public constructor, for
concrete witnesses. Its body is not exposed (the constructor is private), so its projections are
the `ofLimbs_l*` lemmas. -/
def Scalar.ofLimbs (l0 l1 l2 l3 l4 l5 l6 l7 : UInt64) : Scalar := Scalar.mk l0 l1 l2 l3 l4 l5 l6 l7

section
variable (l0 l1 l2 l3 l4 l5 l6 l7 : UInt64)
theorem Scalar.ofLimbs_l0 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l0 = l0 := by
  unfold Scalar.ofLimbs; rfl
theorem Scalar.ofLimbs_l1 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l1 = l1 := by
  unfold Scalar.ofLimbs; rfl
theorem Scalar.ofLimbs_l2 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l2 = l2 := by
  unfold Scalar.ofLimbs; rfl
theorem Scalar.ofLimbs_l3 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l3 = l3 := by
  unfold Scalar.ofLimbs; rfl
theorem Scalar.ofLimbs_l4 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l4 = l4 := by
  unfold Scalar.ofLimbs; rfl
theorem Scalar.ofLimbs_l5 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l5 = l5 := by
  unfold Scalar.ofLimbs; rfl
theorem Scalar.ofLimbs_l6 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l6 = l6 := by
  unfold Scalar.ofLimbs; rfl
theorem Scalar.ofLimbs_l7 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l7 = l7 := by
  unfold Scalar.ofLimbs; rfl
end

end Secp256k1
end CertiFFI.Programs.Signer.Spec
end

@[expose] public section
namespace CertiFFI.Programs.Signer.Spec
namespace Secp256k1

-- BEGIN-PIN Secp256k1/CanonicalBits.lean 28-34
/-- True iff the eight Montgomery limbs are below 2^32 and their value is below n. Fixed-width word arithmetic
    (the packed comparison is the constant-time `Words.lessThanBit`); safe on a secret scalar. -/
def Scalar.isCanonical (a : Scalar) : Bool :=
  a.l0 < 4294967296 && a.l1 < 4294967296 && a.l2 < 4294967296 && a.l3 < 4294967296 &&
  a.l4 < 4294967296 && a.l5 < 4294967296 && a.l6 < 4294967296 && a.l7 < 4294967296 &&
  (Words.mk (a.l0 + (a.l1 <<< (32 : UInt64))) (a.l2 + (a.l3 <<< (32 : UInt64)))
    (a.l4 + (a.l5 <<< (32 : UInt64))) (a.l6 + (a.l7 <<< (32 : UInt64)))).lessThanBit Words.scalarModulus == 1
-- END-PIN

end Secp256k1
end CertiFFI.Programs.Signer.Spec
end
