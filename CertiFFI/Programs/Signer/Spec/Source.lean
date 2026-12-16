/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# Signer source, verbatim: `Words`, `Word.borrowBit`, `Words.lessThanBit` (Phase C lane 2, D1715)

The signer source (`signer-1657-p2`, ELF SHA-256 `07fea54d…`) is a non-`module` Lean package, so a
`module` cannot import it. The definitions the `lessThanBit` card needs are copied here VERBATIM.
Each block between `BEGIN-PIN <file> <first>-<last>` and `END-PIN` is byte-identical to those lines
of `~/fleet/sprint/rta-libuv/base-src/src/<file>`. `Spec/source-pin.py` checks this, along with the
files' SHA-256 against `SOURCE-SHA256SUMS`:
- `Secp256k1/Field.lean` `62d4c9f0…`, lines 6-12;
- `Secp256k1/Bytes.lean` `50246ed6…`, lines 49-51 and 67-75.

Only the enclosing `namespace` lines are added: the source's `Secp256k1`, `Word` and `Words`
namespaces sit under `CertiFFI.Programs.Signer.Spec`.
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

end Words
end Secp256k1
end CertiFFI.Programs.Signer.Spec
end
