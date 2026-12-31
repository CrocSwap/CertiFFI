/- SPDX-License-Identifier: Apache-2.0 -/
module

/-! Low fields in the expressions of a memory way. The mask equality is about
closed numbers. Use `rfl` for literals, even when the register is unknown. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Lift
variable {w : Nat}

theorem masked (x m : BitVec w) (k : Nat) (h : m.toNat = 2^k - 1) :
    (x &&& m).toNat = x.toNat % 2^k := by
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

/-- Also applies when x is a shift or a rotation. -/
theorem masked_lt (x m : BitVec w) (k : Nat) (h : m.toNat = 2^k - 1) :
    (x &&& m).toNat < 2^k := by
  rw [masked x m k h]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

/-- A W-register write or a load index can put a narrower field in a wider register. -/
theorem maskedWidth (x m : BitVec w) (v k : Nat) (h : m.toNat = 2^k - 1) (le : k ≤ v) :
    ((x &&& m).setWidth v).toNat = (x &&& m).toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (masked_lt x m k h) (Nat.pow_le_pow_right (by decide) le))

theorem maskedWidth_lt (x m : BitVec w) (v k : Nat) (h : m.toNat = 2^k - 1) (le : k ≤ v) :
    ((x &&& m).setWidth v).toNat < 2^k :=
  by
    rw [maskedWidth x m v k h le]
    exact masked_lt x m k h

theorem shifted (x m : BitVec w) (s k : Nat) (h : m.toNat = 2^k - 1) :
    ((x >>> s) &&& m).toNat = x.toNat / 2^s % 2^k := by
  rw [masked _ _ k h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Only the low v bits of the incoming register belong to the argument. -/
theorem lowInput (x m : BitVec w) (v k : Nat) (h : m.toNat = 2^k - 1) (le : k ≤ v) :
    (x &&& m).toNat = (x.setWidth v).toNat % 2^k := by
  rw [masked _ _ k h, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)]

theorem rotLow (x m : BitVec w) (s k : Nat) (h : m.toNat = 2^k - 1)
    (fit : s + k ≤ w) (lt : s < w) :
    (x.rotateRight s &&& m).toNat = x.toNat / 2^s % 2^k := by
  rw [masked _ _ k h, BitVec.toNat_rotateRight, Nat.mod_eq_of_lt lt,
    Nat.or_mod_two_pow, Nat.shiftLeft_eq,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show k ≤ w by omega)),
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (show k ≤ w-s by omega)) _),
    Nat.or_zero, Nat.shiftRight_eq_div_pow]

end CertiFFI.Card.Entry.CallSafety.Lift
end
