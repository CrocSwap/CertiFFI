/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryValues

/-! Shifted array element addresses: negative element offsets, folded index constants, and downward pointer walks.
These are rules for proofs of `Works`; the claim is `Works`. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
variable {s : State} {a : ArrayArg}

private theorem ofInt_neg_eq (n : Nat) : BitVec.ofInt 64 (-(n : Int)) = -BitVec.ofNat 64 n := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]

private theorem sub_add_eq (x y z : BitVec 64) : (x - y) + z = x + (-y + z) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem add_comm_assoc (x y z : BitVec 64) : x + (y + z) = (x + z) + y := by
  rw [BitVec.add_comm y z, ← BitVec.add_assoc]

/-- `k` elements in front of element `i`, when `k ≤ i`. -/
theorem itemAt_sub (s : State) (a : ArrayArg) (i k : Nat) (h : k ≤ i) :
    itemAt s a i - BitVec.ofNat 64 (a.size * k) = itemAt s a (i - k) := by
  have e : i = (i - k) + k := (Nat.sub_add_cancel h).symm
  conv => lhs; rw [e]
  rw [← itemAt_add, BitVec.add_sub_cancel]

/-- Adding a negative offset of `k` elements is subtracting `k` elements. -/
theorem itemAt_add_neg (s : State) (a : ArrayArg) (i k : Nat) :
    itemAt s a i + BitVec.ofInt 64 (-(a.size * k : Int)) = itemAt s a i - BitVec.ofNat 64 (a.size * k) := by
  change itemAt s a i + BitVec.ofInt 64 (-((a.size * k : Nat) : Int)) = _
  rw [ofInt_neg_eq, ← BitVec.sub_eq_add_neg]

/-- Adding a negative offset of `k` elements, when `k ≤ i`. -/
theorem itemAt_add_neg_eq (s : State) (a : ArrayArg) (i k : Nat) (h : k ≤ i) :
    itemAt s a i + BitVec.ofInt 64 (-(a.size * k : Int)) = itemAt s a (i - k) :=
  (itemAt_add_neg s a i k).trans (itemAt_sub s a i k h)

/-- Subtracting `k` more elements from a position already `b` elements back. -/
theorem itemAt_back_sub (s : State) (a : ArrayArg) (i b k : Nat) :
    (itemAt s a i - BitVec.ofNat 64 (a.size * b)) - BitVec.ofNat 64 (a.size * k) =
      itemAt s a i - BitVec.ofNat 64 (a.size * (b + k)) := by
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, ← Nat.mul_add]

/-- Moving a shifted-back position forward by `d` net elements. -/
theorem itemAt_back_add_pos (s : State) (a : ArrayArg) (i b d : Nat) (c : BitVec 64)
    (hc : -BitVec.ofNat 64 (a.size * b) + c = BitVec.ofNat 64 (a.size * d)) :
    (itemAt s a i - BitVec.ofNat 64 (a.size * b)) + c = itemAt s a (i + d) := by
  rw [sub_add_eq, hc, itemAt_add]

/-- Moving a shifted-back position forward to cancel the shift. -/
theorem itemAt_back_add_zero (s : State) (a : ArrayArg) (i b : Nat) (c : BitVec 64)
    (hc : -BitVec.ofNat 64 (a.size * b) + c = 0#64) :
    (itemAt s a i - BitVec.ofNat 64 (a.size * b)) + c = itemAt s a i := by
  rw [sub_add_eq, hc, BitVec.add_zero]

/-- Moving a shifted-back position to `k` elements back. -/
theorem itemAt_back_add_neg (s : State) (a : ArrayArg) (i b k : Nat) (c : BitVec 64)
    (hc : -BitVec.ofNat 64 (a.size * b) + c = -BitVec.ofNat 64 (a.size * k)) :
    (itemAt s a i - BitVec.ofNat 64 (a.size * b)) + c = itemAt s a i - BitVec.ofNat 64 (a.size * k) := by
  rw [sub_add_eq, hc, ← BitVec.sub_eq_add_neg]

/-- Adding a shifted index to a position that is `b` elements back. -/
theorem itemAt_back_add_index (s : State) (a : ArrayArg) {i j b : Nat} {y : BitVec 64}
    (hy : itemAt s a i + y = itemAt s a j) :
    (itemAt s a i - BitVec.ofNat 64 (a.size * b)) + y = itemAt s a j - BitVec.ofNat 64 (a.size * b) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-BitVec.ofNat 64 (a.size * b)) y,
    ← BitVec.add_assoc, hy, ← BitVec.sub_eq_add_neg]

/-- Adding `c + y` (a positive constant folded in front of an index) to element `i`. -/
theorem itemAt_add_left_pos (s : State) (a : ArrayArg) {i j d : Nat} {c y : BitVec 64}
    (hy : itemAt s a i + y = itemAt s a j) (hc : c = BitVec.ofNat 64 (a.size * d)) :
    itemAt s a i + (c + y) = itemAt s a (j + d) := by
  rw [add_comm_assoc, hy, hc, itemAt_add]

/-- Adding `c + y` (a negative constant folded in front of an index) to element `i`. -/
theorem itemAt_add_left_neg (s : State) (a : ArrayArg) {i j k : Nat} {c y : BitVec 64}
    (hy : itemAt s a i + y = itemAt s a j) (hc : c = -BitVec.ofNat 64 (a.size * k)) :
    itemAt s a i + (c + y) = itemAt s a j - BitVec.ofNat 64 (a.size * k) := by
  rw [add_comm_assoc, hy, hc, ← BitVec.sub_eq_add_neg]

/-- Adding `y + c` (a positive constant folded behind an index) to element `i`. -/
theorem itemAt_add_right_pos (s : State) (a : ArrayArg) {i j d : Nat} {c y : BitVec 64}
    (hy : itemAt s a i + y = itemAt s a j) (hc : c = BitVec.ofNat 64 (a.size * d)) :
    itemAt s a i + (y + c) = itemAt s a (j + d) := by
  rw [← BitVec.add_assoc, hy, hc, itemAt_add]

/-- Adding `y + c` (a negative constant folded behind an index) to element `i`. -/
theorem itemAt_add_right_neg (s : State) (a : ArrayArg) {i j k : Nat} {c y : BitVec 64}
    (hy : itemAt s a i + y = itemAt s a j) (hc : c = -BitVec.ofNat 64 (a.size * k)) :
    itemAt s a i + (y + c) = itemAt s a j - BitVec.ofNat 64 (a.size * k) := by
  rw [← BitVec.add_assoc, hy, hc, ← BitVec.sub_eq_add_neg]

/-- Adding `y - c` (a positive constant subtracted from an index) to element `i`. -/
theorem itemAt_add_sub_neg (s : State) (a : ArrayArg) {i j k : Nat} {c y : BitVec 64}
    (hy : itemAt s a i + y = itemAt s a j) (hc : c = BitVec.ofNat 64 (a.size * k)) :
    itemAt s a i + (y - c) = itemAt s a j - BitVec.ofNat 64 (a.size * k) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.add_assoc, hy, hc, ← BitVec.sub_eq_add_neg]

/-- Adding `y - c` (a negative constant subtracted from an index) to element `i`. -/
theorem itemAt_add_sub_pos (s : State) (a : ArrayArg) {i j d : Nat} {c y : BitVec 64}
    (hy : itemAt s a i + y = itemAt s a j) (hc : c = -BitVec.ofNat 64 (a.size * d)) :
    itemAt s a i + (y - c) = itemAt s a (j + d) := by
  rw [BitVec.sub_eq_add_neg, hc, BitVec.neg_neg, ← BitVec.add_assoc, hy, itemAt_add]

/-- Element `i` is `b` elements in front of element `i + b`. -/
theorem itemAt_eq_back (s : State) (a : ArrayArg) (i b : Nat) :
    itemAt s a i = itemAt s a (i + b) - BitVec.ofNat 64 (a.size * b) := by
  rw [← itemAt_add, BitVec.add_sub_cancel]

/-- Two positions shifted back by the same number of elements have the same address only if the positions are the same. -/
theorem itemAt_back_inj {n : Nat} (low : (a.place.address s).toNat + a.size * n ≤ 2^55) (pos : 0 < a.size)
    {i j b : Nat} (hi : i ≤ n) (hj : j ≤ n) :
    itemAt s a i - BitVec.ofNat 64 (a.size * b) = itemAt s a j - BitVec.ofNat 64 (a.size * b) ↔ i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have e : itemAt s a i = itemAt s a j := by
    have := congrArg (· + BitVec.ofNat 64 (a.size * b)) h
    simpa [BitVec.sub_add_cancel] using this
  exact (itemAt_inj low pos hi hj).mp e

/-- An unshifted position and a shifted-back position in one array have the same address iff `i + b = j`. -/
theorem itemAt_eq_back_inj {n : Nat} (low : (a.place.address s).toNat + a.size * n ≤ 2^55) (pos : 0 < a.size)
    {i j b : Nat} (hi : i + b ≤ n) (hj : j ≤ n) :
    itemAt s a i = itemAt s a j - BitVec.ofNat 64 (a.size * b) ↔ i + b = j := by
  rw [itemAt_eq_back s a i b]
  exact itemAt_back_inj low pos hi hj

/-- Symmetric form: `itemAt s a i - b*size = itemAt s a j ↔ i = j + b`. -/
theorem itemAt_back_eq_inj {n : Nat} (low : (a.place.address s).toNat + a.size * n ≤ 2^55) (pos : 0 < a.size)
    {i j b : Nat} (hi : i ≤ n) (hj : j + b ≤ n) :
    itemAt s a i - BitVec.ofNat 64 (a.size * b) = itemAt s a j ↔ i = j + b := by
  rw [itemAt_eq_back s a j b]
  exact itemAt_back_inj low pos hi hj

/-- Adding a byte offset `x` that is a multiple of `a.size` reaches element `i + x.toNat / a.size`.
In a load or store, the companion bound `i + x.toNat / a.size < m.a.length` together with
`a.low` (`(a.place.address s).toNat + a.size * m.a.length ≤ 2^55`) ensures
`(a.place.address s).toNat + a.size * i + x.toNat = (a.place.address s).toNat + a.size * (i + x.toNat / a.size) < 2^55 < 2^64`,
so `itemAt s a i + x` neither lands past the end of the array nor wraps modulo `2^64`. -/
theorem itemAt_add_bytes (s : State) (a : ArrayArg) (i : Nat) (x : BitVec 64)
    (h : a.size ∣ x.toNat) :
    itemAt s a i + x = itemAt s a (i + x.toNat / a.size) := by
  rw [← itemAt_add]
  congr 1
  rw [Nat.mul_div_cancel' h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
