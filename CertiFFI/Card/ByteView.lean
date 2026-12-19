/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace CertiFFI.Card.ByteView

/-- All complete bytes of a little-endian value are present at consecutive addresses. -/
def Reads (view : BitVec 64 → Option (BitVec 8)) {n : Nat} (a : BitVec 64)
    (value : BitVec n) : Prop :=
  ∀ j < n / 8, view (a + BitVec.ofNat 64 j) = some (value.extractLsb' (8 * j) 8)

end CertiFFI.Card.ByteView
