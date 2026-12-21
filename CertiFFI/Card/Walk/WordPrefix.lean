/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Table

/-! Extending a contiguous sequence of little-endian words. The bounds
are relative to the start of the buffer. Translation, alignment and the
user address limit are separate obligations at each access. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
set_option autoImplicit false

def WordPrefix (v : Bytes) (base : BitVec 64) (n : Nat) (words : Nat → BitVec 32) : Prop :=
  ∀ i, i < n → ∀ j, j < 4 →
    v (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      some ((words i).extractLsb' (8 * j) 8)

namespace WordPrefix
variable {v : Bytes} {base : BitVec 64} {n : Nat} {w w' : Nat → BitVec 32}

theorem empty (v : Bytes) (base : BitVec 64) (w : Nat → BitVec 32) :
    WordPrefix v base 0 w := by
  intro i hi
  omega

theorem snoc (h : WordPrefix v base n w) (bound : 4 * (n+1) ≤ 2^64)
    (same : ∀ i, i < n → w' i = w i) :
    WordPrefix (patch v (base + BitVec.ofNat 64 (4 * n)) 4
      (fun j => (w' n).extractLsb' (8 * j) 8)) base (n+1) w' := by
  intro i hi j hj
  unfold patch
  by_cases e : i = n
  · subst i
    have off : (base + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 j -
        (base + BitVec.ofNat 64 (4 * n))).toNat = j := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [off, ite_eq_left hj]
  · have lt : i < n := by omega
    have sep : ¬(base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j -
        (base + BitVec.ofNat 64 (4 * n))).toNat < 4 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right sep, same i lt, h i lt j hj]

end WordPrefix
end CertiFFI.Card.Walk
end
