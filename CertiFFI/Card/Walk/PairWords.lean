/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.WordPrefix

/-! Byte obligations for paired loads and stores of 32-bit words in a
walker snapshot. The low word is at the lower address. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.WordPrefix
set_option autoImplicit false
variable {v : Bytes} {base : BitVec 64} {n : Nat} {w : Nat → BitVec 32}

def pair (lo hi : BitVec 32) : BitVec 64 := BitVec.append hi lo

theorem lo_byte (lo hi : BitVec 32) (j : Nat) (hj : j < 4) :
    (pair lo hi).extractLsb' (8 * j) 8 = lo.extractLsb' (8 * j) 8 :=
  BitVec.extractLsb'_append_eq_of_add_le (by omega)

theorem hi_byte (lo hi : BitVec 32) (j : Nat) :
    (pair lo hi).extractLsb' (8 * (4+j)) 8 = hi.extractLsb' (8 * j) 8 := by
  have h : 32 ≤ 8 * (4+j) := by omega
  exact (BitVec.extractLsb'_append_eq_of_le (xlo := lo) (xhi := hi) (len := 8) h).trans
    (by rw [show 8 * (4+j) - 32 = 8 * j by omega])

theorem readPair (h : WordPrefix v base n w) (i : Nat) (hi : i+1 < n) (j : Nat) (hj : j < 8) :
    v (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      some ((pair (w i) (w (i+1))).extractLsb' (8 * j) 8) := by
  by_cases low : j < 4
  · rw [lo_byte _ _ j low]
    exact h i (by omega) j low
  · have addr : base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j =
        base + BitVec.ofNat 64 (4 * (i+1)) + BitVec.ofNat 64 (j-4) := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [show 4 * i + j = 4 * (i+1) + (j-4) by omega]
    rw [addr, h (i+1) hi (j-4) (by omega), ← hi_byte (w i) (w (i+1)) (j-4),
      show 4 + (j-4) = j by omega]

theorem snocPair (h : WordPrefix v base n w) (bound : 4 * (n+2) ≤ 2^64) :
    WordPrefix (patch v (base + BitVec.ofNat 64 (4 * n)) 8
      (fun j => (pair (w n) (w (n+1))).extractLsb' (8 * j) 8)) base (n+2) w := by
  intro i hi j hj
  unfold patch
  by_cases lt : i < n
  · have sep : ¬(base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j -
        (base + BitVec.ofNat 64 (4 * n))).toNat < 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right sep, h i lt j hj]
  · have off : (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j -
        (base + BitVec.ofNat 64 (4 * n))).toNat = 4 * (i-n) + j := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [off, ite_eq_left (by omega)]
    dsimp only
    have cases : i = n ∨ i = n+1 := by omega
    rcases cases with rfl | rfl
    · rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, lo_byte _ _ j hj]
    · rw [show n+1-n = 1 by omega, Nat.mul_one, hi_byte]

end CertiFFI.Card.Walk.WordPrefix
end
