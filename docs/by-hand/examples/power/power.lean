abbrev U := BitVec 64
layout Demo from image using AAPCS64
def m (x n : U) : U := x ^ n.toNat

theorem square (x : U) (k : Nat) : (x * x) ^ k = x ^ (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, BitVec.pow_succ, BitVec.pow_succ, BitVec.pow_succ, ih, BitVec.mul_assoc]

theorem half (r x n : U) :
    (if (n &&& 1#64) ≠ 0 then r * x else r) * (x * x) ^ (n >>> (1 : Nat)).toNat = r * x ^ n.toNat := by
  have e : (n >>> (1 : Nat)).toNat = n.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have b : (n &&& 1#64).toNat = n.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  rw [e, square]
  by_cases h : (n &&& 1#64) = 0
  · have z : n.toNat % 2 = 0 := by rw [← b, h]; rfl
    rw [ite_eq_right (by simp [h]), show 2 * (n.toNat / 2) = n.toNat by omega]
  · have z : n.toNat % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n.toNat with c | c
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [b, c]; rfl)) h
      · exact c
    have t : n.toNat = 2 * (n.toNat / 2) + 1 := by omega
    have p : x ^ n.toNat = x ^ (2 * (n.toNat / 2)) * x := by rw [← BitVec.pow_succ, ← t]
    rw [ite_eq_left h, p, BitVec.mul_assoc, BitVec.mul_comm x]

theorem rounds (k : Nat) : ∀ r n x : U, n.toNat ≤ k → n ≠ 0#64 → Demo.power.From4 image (r * x ^ n.toNat) r n x := by
  induction k with
  | zero =>
    intro r n x small more
    exact absurd (BitVec.eq_of_toNat_eq (Nat.le_zero.mp small)) more
  | succ k ih =>
    intro r n x small more
    rw [← half]
    by_cases last : n >>> (1 : Nat) = 0#64
    · exact Demo.power.way3 last (by rw [last]; exact (BitVec.mul_one _).symm)
    · refine Demo.power.way2 last (ih _ _ _ ?_ last)
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega

theorem all (x n : U) : Demo.power.From0 image (m x n) x n := by
  by_cases none : n = 0#64
  · exact Demo.power.way0 none (by rw [none]; rfl)
  · have h := rounds n.toNat 1#64 n x (Nat.le_refl _) none
    rw [BitVec.one_mul] at h
    exact Demo.power.way1 none h

certify Demo.power (x : U @ x0) (n : U @ x1) returns x0 frame 0 keeps abi
  models m by
  exact all x n
