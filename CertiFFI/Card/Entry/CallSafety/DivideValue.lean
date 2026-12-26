/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.CompareValue

/-! Division by a constant.

Compilers divide by a constant with a wide product and a shift. The rules here turn that code back
into the division, for every multiplier `M` and shift `k` for which it is exact. The divisor is
computed from the two, so a different divisor in the claim stays visible. Each rule has a side
condition on numbers only, which the kernel decides. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.DivideValue
set_option autoImplicit false

/-- `d` with `M * d` just above `2 ^ k`: the divisor that a multiplication by `M` and a shift by `k` stand for. -/
theorem core {n d M k e : Nat} (hd : 0 < d) (h : M * d = 2 ^ k + e) (small : n * e < 2 ^ k) :
    n * M / 2 ^ k = n / d := by
  have split := Nat.div_add_mod n d
  have rest := Nat.mod_lt n hd
  generalize n / d = q at *
  generalize n % d = r at *
  subst split
  generalize 2 ^ k = P at *
  apply Nat.div_eq_of_lt_le
  · have : (d * q + r) * M = q * (M * d) + r * M := by grind
    rw [this, h, Nat.mul_add]; omega
  · have key : d * ((d * q + r) * M) < d * ((q + 1) * P) := by
      have a : d * ((d * q + r) * M) = (d * q + r) * (M * d) := by grind
      rw [a, h, Nat.mul_add]
      have b : (r + 1) * P ≤ d * P := Nat.mul_le_mul_right P rest
      have c : (d * q + r) * P = d * q * P + r * P := Nat.add_mul ..
      have e' : d * ((q + 1) * P) = d * q * P + d * P := by grind
      have f : (r + 1) * P = r * P + P := Nat.succ_mul ..
      omega
    exact Nat.lt_of_mul_lt_mul_left key

abbrev divisor (M k : Nat) : Nat := (2 ^ k + M - 1) / M

/-- What must hold so that the quotient is right for every `n < 2 ^ v`. -/
abbrev exact (v M k : Nat) : Prop :=
  0 < divisor M k ∧ 2 ^ k ≤ M * divisor M k ∧ 2 ^ v * (M * divisor M k - 2 ^ k) ≤ 2 ^ k

theorem natDiv {v n M k : Nat} (h : exact v M k) (hn : n < 2 ^ v) : n * M / 2 ^ k = n / divisor M k := by
  obtain ⟨pos, above, small⟩ := h
  refine core (e := M * divisor M k - 2 ^ k) pos (by omega) ?_
  by_cases z : M * divisor M k - 2 ^ k = 0
  · rw [z, Nat.mul_zero]; exact Nat.two_pow_pos k
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn (Nat.pos_of_ne_zero z)) small

/-- Multiply and shift is a division. `v` is the width of the number, `W` that of the product. -/
theorem unsigned {v W : Nat} (x : BitVec v) (M k : Nat)
    (h : v ≤ W ∧ 2 ^ v * M ≤ 2 ^ W ∧ M < 2 ^ W ∧ divisor M k < 2 ^ v ∧ exact v M k) :
    (x.setWidth W * BitVec.ofNat W M) >>> k = (x / BitVec.ofNat v (divisor M k)).setWidth W := by
  obtain ⟨wide, room, fits, small, ok⟩ := h
  have hx := x.isLt
  have grow : 2 ^ v ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) wide
  have prod : x.toNat * M < 2 ^ W := by
    by_cases z : M = 0
    · rw [z, Nat.mul_zero]; exact Nat.two_pow_pos W
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.pos_of_ne_zero z)) room
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx grow), Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt prod, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow, natDiv ok hx,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_of_lt_of_le hx grow))]

/-- The same after a shift, as compilers do it for an even divisor. -/
theorem shifted {v W : Nat} (x : BitVec v) (p M k : Nat)
    (h : v ≤ W ∧ p ≤ v ∧ 2 ^ (v - p) * M ≤ 2 ^ W ∧ M < 2 ^ W ∧ divisor M k * 2 ^ p < 2 ^ v ∧ exact (v - p) M k) :
    ((x >>> p).setWidth W * BitVec.ofNat W M) >>> k = (x / BitVec.ofNat v (divisor M k * 2 ^ p)).setWidth W := by
  obtain ⟨wide, hp, room, fits, small, ok⟩ := h
  have hx : x.toNat / 2 ^ p < 2 ^ (v - p) := by
    apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add, Nat.add_sub_cancel' hp]; exact x.isLt
  have grow : 2 ^ v ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) wide
  have hv : x.toNat / 2 ^ p < 2 ^ W :=
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_of_lt_of_le x.isLt grow)
  have prod : x.toNat / 2 ^ p * M < 2 ^ W := by
    by_cases z : M = 0
    · rw [z, Nat.mul_zero]; exact Nat.two_pow_pos W
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.pos_of_ne_zero z)) room
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow x.toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt prod, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow, natDiv ok hx,
    Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ p),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_of_lt_of_le x.isLt grow))]

/-- For some divisors `M` needs one bit more than the register has. Compilers add the number itself instead. -/
theorem rounded {v W : Nat} (x : BitVec v) (M s : Nat)
    (h : v + v ≤ W ∧ 0 < v ∧ M < 2 ^ v ∧ divisor (2 ^ v + M) (v + 1 + s) < 2 ^ v ∧ exact v (2 ^ v + M) (v + 1 + s)) :
    (((x.setWidth W * BitVec.ofNat W M) >>> v).setWidth v + (x - ((x.setWidth W * BitVec.ofNat W M) >>> v).setWidth v) >>> 1) >>> s
      = x / BitVec.ofNat v (divisor (2 ^ v + M) (v + 1 + s)) := by
  let t := ((x.setWidth W * BitVec.ofNat W M) >>> v).setWidth v
  change (t + (x - t) >>> 1) >>> s = _
  obtain ⟨wide, pos, fits, small, ok⟩ := h
  have hx := x.isLt
  have grow : 2 ^ v ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
  have sq : 2 ^ v * 2 ^ v ≤ 2 ^ W := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) wide
  have prod : x.toNat * M < 2 ^ W := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hx fits) sq
  have ht : x.toNat * M / 2 ^ v ≤ x.toNat :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm (2 ^ v)]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt fits))
  have tv : t.toNat = x.toNat * M / 2 ^ v := by
    simp only [t]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx grow), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le fits grow),
      Nat.mod_eq_of_lt prod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ht hx)]
  have whole := natDiv ok hx
  have half : t.toNat + (x.toNat - t.toNat) / 2 = x.toNat * (2 ^ v + M) / 2 ^ v / 2 := by
    rw [Nat.mul_add, Nat.add_comm (x.toNat * 2 ^ v), Nat.add_mul_div_right _ _ (Nat.two_pow_pos v), ← tv]
    rw [← tv] at ht; omega
  have le : t ≤ x := by rw [BitVec.le_def, tv]; exact ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le le,
    Nat.shiftRight_eq_div_pow _ 1, Nat.pow_one, Nat.mod_eq_of_lt (by rw [tv] at *; omega), half,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    show 2 ^ v * (2 * 2 ^ s) = 2 ^ (v + 1 + s) by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc],
    whole, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-! Signed, 32 bits: the product has 64 bits. -/

/-- The shift rounds down, the division towards zero. -/
theorem intDiv {z : Int} {M k d B : Nat} (hd : 0 < d) (above : 2 ^ k < M * d) (small : B * (M * d - 2 ^ k) ≤ 2 ^ k)
    (hz : z.natAbs ≤ B) (edge : z < B ∨ B * (M * d - 2 ^ k) < 2 ^ k) :
    z * M / (2 ^ k : Nat) = z.tdiv d - (if z < 0 then 1 else 0) := by
  by_cases neg : z < 0
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, z = -(n : Int) := ⟨z.natAbs, by omega⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast] at hz
    have pos : 0 < n := by omega
    have low : n / d * d ≤ n := Nat.div_mul_le_self n d
    have next : n < (n / d + 1) * d := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n hd
    have least : 2 ^ k * (n / d) < n * M := by
      apply Nat.lt_of_mul_lt_mul_right (a := d)
      have a : 2 ^ k * (n / d * d) ≤ 2 ^ k * n := Nat.mul_le_mul_left _ low
      have b : 2 ^ k * n < M * d * n := Nat.mul_lt_mul_of_pos_right above pos
      have e : 2 ^ k * (n / d) * d = 2 ^ k * (n / d * d) := Nat.mul_assoc ..
      have f : n * M * d = M * d * n := by grind
      omega
    have most : n * M ≤ 2 ^ k * (n / d) + 2 ^ k := by
      apply Nat.le_of_mul_le_mul_right (c := d) _ hd
      have a : n * (M * d - 2 ^ k) ≤ 2 ^ k := Nat.le_trans (Nat.mul_le_mul_right _ hz) small
      have b : n * M * d = n * 2 ^ k + n * (M * d - 2 ^ k) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (Nat.le_of_lt above), Nat.mul_assoc]
      have c : (n + 1) * 2 ^ k ≤ (n / d + 1) * d * 2 ^ k := Nat.mul_le_mul_right _ next
      have e : (n / d + 1) * d * 2 ^ k = (2 ^ k * (n / d) + 2 ^ k) * d := by grind
      have f : (n + 1) * 2 ^ k = n * 2 ^ k + 2 ^ k := Nat.succ_mul ..
      omega
    obtain ⟨r, split⟩ := Nat.exists_eq_add_of_lt least
    rw [ite_eq_left neg, Int.neg_tdiv, ← Int.ofNat_tdiv, Int.neg_mul, ← Int.natCast_mul]
    generalize n * M = N at *
    generalize n / d = u at *
    generalize 2 ^ k = P at *
    subst split
    have hP : (P : Int) ≠ 0 := by omega
    rw [show -((P * u + r + 1 : Nat) : Int) = (P - r - 1 : Int) + P * (-(u : Int) - 1) by push_cast; grind,
      Int.add_mul_ediv_left _ _ hP, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, z = (n : Int) := ⟨z.natAbs, by omega⟩
    rw [Int.natAbs_natCast] at hz
    have close : n * (M * d - 2 ^ k) < 2 ^ k := by
      rcases edge with less | strict
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) small
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hz) strict
    rw [ite_eq_right neg, ← Int.ofNat_tdiv, ← Int.natCast_mul, ← Int.natCast_ediv, core hd (by omega) close, Int.sub_zero]

/-- What must hold so that the signed quotient is right for every number of 32 bits. -/
abbrev exactInt (M k : Nat) : Prop :=
  1 < divisor M k ∧ divisor M k < 2 ^ 31 ∧ M < 2 ^ 32 ∧ 32 ≤ k ∧ k < 64 ∧
    2 ^ k < M * divisor M k ∧ 2 ^ 31 * (M * divisor M k - 2 ^ k) ≤ 2 ^ k

theorem bound (x : BitVec 32) : x.toInt.natAbs ≤ 2 ^ 31 := by
  have := x.toInt_lt; have := x.le_toInt; omega

theorem productInt (x : BitVec 32) (m : BitVec 64) (h : m.toInt.natAbs < 2 ^ 32) :
    (x.signExtend 64 * m).toInt = x.toInt * m.toInt := by
  have b := bound x
  have c : (x.toInt * m.toInt).natAbs < 2 ^ 63 := by
    rw [Int.natAbs_mul]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ b) (by omega)
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide), Int.bmod_eq_of_le (by omega) (by omega)]

theorem narrow (y : BitVec 64) (lo : -(2 ^ 31 : Int) ≤ y.toInt) (hi : y.toInt < 2 ^ 31) :
    (y.setWidth 32).toInt = y.toInt := by
  rw [BitVec.toInt_setWidth]
  rw [BitVec.toInt_eq_toNat_cond] at *
  have := y.isLt
  rw [Int.bmod_def]
  split at * <;> omega

/-- The high part of the product, as a number. `z` is the number, or its negation for a negative multiplier. -/
theorem shiftInt (x : BitVec 32) (m : BitVec 64) (z : Int) (M k : Nat) (h : exactInt M k)
    (hz : z.natAbs ≤ 2 ^ 31) (hm : x.toInt * m.toInt = z * M) (sm : m.toInt.natAbs < 2 ^ 32)
    (edge : z < 2 ^ 31 ∨ 2 ^ 31 * (M * divisor M k - 2 ^ k) < 2 ^ k) :
    ((x.signExtend 64 * m).sshiftRight k).toInt = z.tdiv (divisor M k) - (if z < 0 then 1 else 0) ∧
    (((x.signExtend 64 * m).sshiftRight k).setWidth 32).toInt = z.tdiv (divisor M k) - (if z < 0 then 1 else 0) ∧
    (z.tdiv (divisor M k)).natAbs ≤ 2 ^ 30 := by
  obtain ⟨two, top, small, low, high, above, close⟩ := h
  have e : ((x.signExtend 64 * m).sshiftRight k).toInt = z.tdiv (divisor M k) - (if z < 0 then 1 else 0) := by
    rw [BitVec.toInt_sshiftRight, productInt x m sm, Int.shiftRight_eq_div_pow, hm]
    exact intDiv (by omega) above close hz (by omega)
  have b : (z.tdiv (divisor M k)).natAbs ≤ 2 ^ 30 := by
    rw [Int.natAbs_tdiv, Int.natAbs_natCast]
    exact Nat.le_trans (Nat.div_le_div_left two (by decide)) (Nat.div_le_of_le_mul (by omega))
  refine ⟨e, ?_, b⟩
  rw [narrow, e] <;> rw [e] <;> split <;> omega

theorem positive {N k : Nat} (h : exactInt N k) : (BitVec.ofNat 64 N).toInt = N := by
  have := h.2.2.1
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> omega

theorem negative {N k : Nat} (big : N < 2 ^ 64) (h : exactInt (2 ^ 64 - N) k) :
    (BitVec.ofNat 64 N).toInt = -((2 ^ 64 - N : Nat) : Int) := by
  have := h.2.2.1
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> omega

theorem boundOf {w : Nat} (x : BitVec w) : x.toInt.natAbs ≤ 2 ^ (w - 1) := by
  rcases w with _ | w
  · rw [BitVec.eq_nil x]; decide
  · have a := BitVec.toInt_lt (x := x); have b := BitVec.le_toInt x
    simp only [Nat.add_sub_cancel] at *
    have e : ((2 ^ w : Nat) : Int) = 2 ^ w := by push_cast; rfl
    omega

theorem quotientOf {w : Nat} (x : BitVec w) (D : Nat) (two : 1 < D) (top : D < 2 ^ (w - 1)) :
    (x.sdiv (BitVec.ofNat w D)).toInt = x.toInt.tdiv D := by
  have pos : 1 < w := by
    rcases w with _ | _ | w <;> simp at top <;> omega
  have full : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have d : (BitVec.ofNat w D).toInt = D := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have b := boundOf x
  have q : (x.toInt.tdiv D).natAbs ≤ 2 ^ (w - 1) / 2 := by
    rw [Int.natAbs_tdiv, Int.natAbs_natCast]
    exact Nat.le_trans (Nat.div_le_div_left two (by decide)) (Nat.div_le_div_right b)
  rw [BitVec.toInt_sdiv, d, Int.bmod_eq_of_le (by omega) (by omega)]

/-- A signed division by a power of two adds the largest remainder to a negative number. -/
theorem powerOf {w : Nat} (x c : BitVec w) (s : Nat) (h : 0 < s ∧ s < w - 1 ∧ c.toNat + 1 = 2 ^ s) :
    (if x.toInt < 0 then x + c else x).sshiftRight s = x.sdiv (BitVec.ofNat w (2 ^ s)) := by
  obtain ⟨pos, small, hc⟩ := h
  have two : 1 < 2 ^ s := Nat.one_lt_two_pow (by omega)
  have top : 2 ^ s < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) small
  have full : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have b := boundOf x
  have q := quotientOf x (2 ^ s) two top
  have ci : c.toInt = (2 ^ s : Nat) - 1 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  apply BitVec.eq_of_toInt_eq
  rw [q, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split
  · rename_i neg
    rw [BitVec.toInt_add, ci, Int.bmod_eq_of_le (by omega) (by omega)]
    obtain ⟨n, hn⟩ : ∃ n : Nat, x.toInt = -(n : Int) := ⟨x.toInt.natAbs, by omega⟩
    rw [hn, Int.neg_tdiv, ← Int.ofNat_tdiv]
    generalize 2 ^ s = P at *
    have a := Nat.div_add_mod n P
    have r := Nat.mod_lt n (show 0 < P by omega)
    generalize n / P = u at *
    generalize n % P = v at *
    subst a
    rw [show -((P * u + v : Nat) : Int) + ((P : Int) - 1) = (P - 1 - v : Int) + P * (-(u : Int)) by push_cast; grind,
      Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]
  · obtain ⟨n, hn⟩ : ∃ n : Nat, x.toInt = (n : Int) := ⟨x.toInt.natAbs, by omega⟩
    rw [hn, ← Int.ofNat_tdiv, Int.natCast_ediv]

theorem halfOf {w : Nat} (x : BitVec w) (n : Nat) (h : n + 1 = w ∧ 2 < w) :
    (x + x >>> n).sshiftRight 1 = x.sdiv (BitVec.ofNat w 2) := by
  obtain ⟨hn, two⟩ := h
  have p := powerOf x (BitVec.ofNat w 1) 1 ⟨by decide, by omega, by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]⟩
  have e : x + x >>> n = if x.toInt < 0 then x + BitVec.ofNat w 1 else x := by
    have full : 2 ^ w = 2 * 2 ^ n := by rw [← Nat.pow_succ', ← hn]
    have := x.isLt
    have big : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
    have t : (x >>> n).toNat = if x.toInt < 0 then 1 else 0 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
      generalize 2 ^ n = P at *
      by_cases g : P ≤ x.toNat
      · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; repeat' split
        all_goals omega
      · rw [Nat.div_eq_of_lt (by omega)]; repeat' split
        all_goals omega
    split at t
    · rename_i g; rw [ite_eq_left g]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [t, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rename_i g; rw [ite_eq_right g, BitVec.eq_of_toNat_eq (x := x >>> n) (y := 0#w) (by rw [t]; simp), BitVec.add_zero]
  rw [e, p]

theorem signed (x : BitVec 32) (N k : Nat) (h : exactInt N k) :
    ((x.signExtend 64 * BitVec.ofNat 64 N).sshiftRight k).setWidth 32 =
      x.sdiv (BitVec.ofNat 32 (divisor N k)) - (if x.toInt < 0 then 1#32 else 0#32) := by
  have p := positive h
  obtain ⟨-, q, b⟩ := shiftInt x _ x.toInt N k h (bound x) (by rw [p]) (by rw [p]; have := h.2.2.1; omega) (.inl x.toInt_lt)
  have s := quotientOf x _ h.1 h.2.1
  apply BitVec.eq_of_toInt_eq
  rw [q, BitVec.toInt_sub, s]
  generalize x.toInt.tdiv _ = t at *
  have one : (1#32).toInt = 1 := by decide
  have zero : (0#32).toInt = 0 := by decide
  split <;> simp only [one, zero] <;> rw [Int.bmod_eq_of_le] <;> omega

theorem signedNeg (x : BitVec 32) (N k : Nat) (big : N < 2 ^ 64 ∧ exactInt (2 ^ 64 - N) k ∧
    2 ^ 31 * ((2 ^ 64 - N) * divisor (2 ^ 64 - N) k - 2 ^ k) < 2 ^ k) :
    ((x.signExtend 64 * BitVec.ofNat 64 N).sshiftRight k).setWidth 32 =
      -x.sdiv (BitVec.ofNat 32 (divisor (2 ^ 64 - N) k)) - (if 0 < x.toInt then 1#32 else 0#32) := by
  obtain ⟨big, h, strict⟩ := big
  have p := negative big h
  obtain ⟨-, q, b⟩ := shiftInt x _ (-x.toInt) _ k h (by have := bound x; omega) (by rw [p]; grind)
    (by rw [p]; have := h.2.2.1; omega) (.inr strict)
  have s := quotientOf x _ h.1 h.2.1
  rw [Int.neg_tdiv] at q b
  apply BitVec.eq_of_toInt_eq
  rw [q, BitVec.toInt_sub, BitVec.toInt_neg, s]
  generalize x.toInt.tdiv _ = t at *
  have one : (1#32).toInt = 1 := by decide
  have zero : (0#32).toInt = 0 := by decide
  have in32 : (-t).bmod (2 ^ 32) = -t := Int.bmod_eq_of_le (by omega) (by omega)
  rw [in32]
  by_cases c : 0 < x.toInt
  · rw [ite_eq_left c, ite_eq_left (by omega), one, Int.bmod_eq_of_le] <;> omega
  · rw [ite_eq_right c, ite_eq_right (by omega), zero, Int.bmod_eq_of_le] <;> omega

/-- The sign bit of the high part is the sign of the number. -/
theorem top32 (y : BitVec 32) : y >>> 31 = if y.toInt < 0 then 1#32 else 0#32 := by
  apply BitVec.eq_of_toNat_eq
  have := y.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toInt_eq_toNat_cond, Nat.shiftRight_eq_div_pow]
  repeat' split
  all_goals simp
  all_goals omega

theorem top64 (y : BitVec 64) (k : Nat) :
    (y >>> 63).setWidth 32 = if (y.sshiftRight k).toInt < 0 then 1#32 else 0#32 := by
  have s : ((y.sshiftRight k).toInt < 0) ↔ y.toInt < 0 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    have := Int.ediv_lt_iff_lt_mul (a := y.toInt) (b := 0) (c := (2 ^ k : Nat)) (by have := Nat.two_pow_pos k; omega)
    rwa [Int.zero_mul] at this
  have := y.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [s]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toInt_eq_toNat_cond, Nat.shiftRight_eq_div_pow]
  repeat' split
  all_goals simp
  all_goals omega

theorem mulNeg {x : Int} {N : Nat} (pos : 0 < N) : (x * N < 0 ↔ x < 0) ∧ (x * -(N : Int) < 0 ↔ 0 < x) := by
  have a : x * N < 0 ↔ x < 0 := by
    have := Int.mul_lt_mul_right (a := N) (b := x) (c := 0) (by omega)
    rwa [Int.zero_mul] at this
  have b : 0 < x * N ↔ 0 < x := by
    have := Int.mul_lt_mul_right (a := N) (b := 0) (c := x) (by omega)
    rwa [Int.zero_mul] at this
  exact ⟨a, by rw [Int.mul_neg]; omega⟩

theorem signTop (x : BitVec 32) (m : BitVec 64) (k : Nat) (sm : m.toInt.natAbs < 2 ^ 32) (hk : 32 ≤ k ∧ k < 64) :
    (((x.signExtend 64 * m).sshiftRight k).setWidth 32) >>> 31 = (if x.toInt * m.toInt < 0 then 1#32 else 0#32) ∧
    ((x.signExtend 64 * m) >>> 63).setWidth 32 = if x.toInt * m.toInt < 0 then 1#32 else 0#32 := by
  have e := productInt x m sm
  have b := bound x
  have c : (x.toInt * m.toInt).natAbs < 2 ^ 63 := by
    rw [Int.natAbs_mul]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ b) (by omega)
  have q : ((x.signExtend 64 * m).sshiftRight k).toInt = x.toInt * m.toInt / (2 ^ k : Nat) := by
    rw [BitVec.toInt_sshiftRight, e, Int.shiftRight_eq_div_pow]
  have p : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk.1
  have neg := Int.ediv_lt_iff_lt_mul (a := x.toInt * m.toInt) (b := 0) (c := (2 ^ k : Nat)) (by omega)
  rw [Int.zero_mul] at neg
  generalize x.toInt * m.toInt = z at *
  have lo : -(2 ^ 31 : Int) ≤ z / (2 ^ k : Nat) := by
    apply Int.le_ediv_of_mul_le (by omega); generalize 2 ^ k = P at *; omega
  have hi : z / (2 ^ k : Nat) < (2 ^ 31 : Int) := by
    apply Int.ediv_lt_of_lt_mul (by omega); generalize 2 ^ k = P at *; omega
  constructor
  · rw [top32, narrow _ (by rw [q]; exact lo) (by rw [q]; exact hi), q]; simp only [neg]
  · rw [top64 _ k, q]; simp only [neg]

abbrev factor (N : Nat) : Prop := 0 < N ∧ N < 2 ^ 32

theorem factorPos {N : Nat} (h : factor N) : (BitVec.ofNat 64 N).toInt = N := by
  have := h.2
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> omega

theorem factorNeg {N : Nat} (big : N < 2 ^ 64) (h : factor (2 ^ 64 - N)) :
    (BitVec.ofNat 64 N).toInt = -((2 ^ 64 - N : Nat) : Int) := by
  have := h.2
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> omega

/-! Compilers read the sign from the product. -/
theorem sign32 (x : BitVec 32) (N k : Nat) (h : factor N ∧ 32 ≤ k ∧ k < 64) :
    (((x.signExtend 64 * BitVec.ofNat 64 N).sshiftRight k).setWidth 32) >>> 31 = if x.toInt < 0 then 1#32 else 0#32 := by
  have p := factorPos h.1
  rw [(signTop x _ k (by rw [p]; have := h.1.2; omega) h.2).1, p]; simp only [(mulNeg h.1.1).1]

theorem sign32Neg (x : BitVec 32) (N k : Nat) (h : (N < 2 ^ 64 ∧ factor (2 ^ 64 - N)) ∧ 32 ≤ k ∧ k < 64) :
    (((x.signExtend 64 * BitVec.ofNat 64 N).sshiftRight k).setWidth 32) >>> 31 = if 0 < x.toInt then 1#32 else 0#32 := by
  have p := factorNeg h.1.1 h.1.2
  rw [(signTop x _ k (by rw [p]; have := h.1.2.2; omega) h.2).1, p]; simp only [(mulNeg h.1.2.1).2]

theorem sign64 (x : BitVec 32) (N : Nat) (h : factor N) :
    ((x.signExtend 64 * BitVec.ofNat 64 N) >>> 63).setWidth 32 = if x.toInt < 0 then 1#32 else 0#32 := by
  have p := factorPos h
  rw [(signTop x _ 32 (by rw [p]; have := h.2; omega) (by decide)).2, p]; simp only [(mulNeg h.1).1]

theorem sign64Neg (x : BitVec 32) (N : Nat) (h : N < 2 ^ 64 ∧ factor (2 ^ 64 - N)) :
    ((x.signExtend 64 * BitVec.ofNat 64 N) >>> 63).setWidth 32 = if 0 < x.toInt then 1#32 else 0#32 := by
  have p := factorNeg h.1 h.2
  rw [(signTop x _ 32 (by rw [p]; have := h.2.2; omega) (by decide)).2, p]; simp only [(mulNeg h.2.1).2]

theorem halfShift (x : BitVec 32) (m : BitVec 64) :
    ((x.signExtend 64 * m) >>> 32).setWidth 32 = ((x.signExtend 64 * m).sshiftRight 32).setWidth 32 := by
  generalize x.signExtend 64 * m = y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight]
  have a : decide (64 ≤ i) = false := by simp; omega
  have b : 32 + i < 64 := by omega
  simp [a, b]

theorem twoShifts (y : BitVec 64) (s : Nat) :
    ((y.sshiftRight 32).setWidth 32).sshiftRight s = (y.sshiftRight (32 + s)).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have m : ((y.sshiftRight 32).setWidth 32).msb = y.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    simp
  have a : decide (64 ≤ i) = false := by simp; omega
  have c : decide (32 ≤ i) = false := by simp; omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, m, a, c, hi, decide_true, Bool.true_and, Bool.not_false]
  by_cases h : s + i < 32
  · have d : 32 + (s + i) < 64 := by omega
    have d' : 32 + s + i < 64 := by omega
    have g : decide (64 ≤ s + i) = false := by simp; omega
    rw [ite_eq_left h, ite_eq_left d']
    simp [h, d, g, Nat.add_assoc]
  · have d' : ¬ 32 + s + i < 64 := by omega
    rw [ite_eq_right h, ite_eq_right d']

/-- The multiplier needs one bit more: the number is added to the high half, or subtracted from it. -/
theorem addNumber (x : BitVec 32) (m : BitVec 64) :
    x + ((x.signExtend 64 * m) >>> 32).setWidth 32 = ((x.signExtend 64 * (m + 4294967296#64)) >>> 32).setWidth 32 := by
  have e : x.signExtend 64 * (m + 4294967296#64) = x.signExtend 64 * m + x.signExtend 64 * 4294967296#64 := BitVec.mul_add
  rw [e]
  generalize x.signExtend 64 * m = p
  have w := BitVec.toNat_signExtend x (v := 64)
  have hx := x.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at w
  have y : (x.signExtend 64 * 4294967296#64).toNat = x.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_mul, w, BitVec.toNat_ofNat]; split <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    BitVec.toNat_add, y, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32),
    Nat.mod_mod, Nat.add_mod_mod, Nat.add_comm]

theorem subNumber (x : BitVec 32) (m : BitVec 64) :
    ((x.signExtend 64 * m) >>> 32).setWidth 32 - x = ((x.signExtend 64 * (m - 4294967296#64)) >>> 32).setWidth 32 := by
  have e := addNumber x (m - 4294967296#64)
  rw [BitVec.sub_add_cancel] at e
  rw [← e, BitVec.add_comm, BitVec.add_sub_cancel]

/-! The products of the machine. -/
theorem low (n : Nat) : ArmFull.Functions.integer_subrange (n : Int) 63 0 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 (n : Int))).toNat = (BitVec.ofNat 64 n).toNat
  rw [BitVec.ofInt_natCast, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem lowInt (n : Int) : ArmFull.Functions.integer_subrange n 63 0 = BitVec.ofInt 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 n)).toNat = (BitVec.ofInt 64 n).toNat
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

theorem lowInt32 (n : Int) : ArmFull.Functions.integer_subrange n 31 0 = BitVec.ofInt 32 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 32 (BitVec.ofInt 33 n)).toNat = (BitVec.ofInt 32 n).toNat
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

theorem high (n : Nat) : ArmFull.Functions.integer_subrange (n : Int) 127 64 = BitVec.ofNat 64 (n / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 64 64 (BitVec.ofInt 129 (n : Int))).toNat = (BitVec.ofNat 64 (n / 2 ^ 64)).toNat
  rw [BitVec.ofInt_natCast, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem umulh (x m : BitVec 64) : ArmFull.Functions.integer_subrange ((x.toNat : Int) * (m.toNat : Int)) 127 64 =
    ((x.setWidth 128 * m.setWidth 128) >>> 64).setWidth 64 := by
  rw [← Int.natCast_mul, high]
  apply BitVec.eq_of_toNat_eq
  have p := Nat.mul_lt_mul'' x.isLt m.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := x.toNat) (by omega),
    Nat.mod_eq_of_lt (a := m.toNat) (by omega), Nat.mod_eq_of_lt (a := _ * _) (by omega)]

theorem highInt (n : Int) :
    ArmFull.Functions.integer_subrange n 127 64 = (BitVec.ofInt 128 n >>> 64).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 64 64 (BitVec.ofInt 129 n)).toNat = (BitVec.setWidth 64 (BitVec.ofInt 128 n >>> 64)).toNat
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  omega

theorem smulh (x m : BitVec 64) : ArmFull.Functions.integer_subrange (x.toInt * m.toInt) 127 64 =
    ((x.signExtend 128 * m.signExtend 128) >>> 64).setWidth 64 := by
  rw [highInt, BitVec.ofInt_mul]; rfl

theorem umaddl {v : Nat} (a : BitVec 64) (x m : BitVec v) :
    ArmFull.Functions.integer_subrange ((a.toNat : Int) + (x.toNat : Int) * (m.toNat : Int)) 63 0 =
      a + x.setWidth 64 * m.setWidth 64 := by
  rw [← Int.natCast_mul, ← Int.natCast_add, low]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem smaddl (a : BitVec 64) (x m : BitVec 32) :
    ArmFull.Functions.integer_subrange (a.toInt + x.toInt * m.toInt) 63 0 =
      a + x.signExtend 64 * m.signExtend 64 := by
  rw [lowInt, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt]; rfl

theorem msub64 (a x m : BitVec 64) :
    ArmFull.Functions.integer_subrange ((a.toNat : Int) - (x.toNat : Int) * (m.toNat : Int)) 63 0 = a - x * m := by
  rw [lowInt, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul]
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]
  rfl

theorem msub32 (a x m : BitVec 32) :
    BitVec.setWidth 64 (ArmFull.Functions.integer_subrange ((a.toNat : Int) - (x.toNat : Int) * (m.toNat : Int)) 31 0) =
      BitVec.setWidth 64 (a - x * m) := by
  refine congrArg (BitVec.setWidth 64 : BitVec 32 → BitVec 64) ?_
  rw [lowInt32, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul]
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]

theorem madd32 (a x m : BitVec 32) :
    BitVec.setWidth 64 (ArmFull.Functions.integer_subrange ((a.toNat : Int) + (x.toNat : Int) * (m.toNat : Int)) 31 0) =
      BitVec.setWidth 64 (a + x * m) := by
  refine congrArg (BitVec.setWidth 64 : BitVec 32 → BitVec 64) ?_
  rw [lowInt32, BitVec.ofInt_add, BitVec.ofInt_mul]
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! Remainders, by the quotient. -/
theorem remainder {w : Nat} (x d : BitVec w) : x % d = x - d * (x / d) := by
  apply BitVec.eq_of_toNat_eq
  have a := Nat.div_add_mod x.toNat d.toNat
  have hx := x.isLt
  have e : (d * (x / d)).toNat = d.toNat * (x.toNat / d.toNat) := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; omega), e, BitVec.toNat_umod]; omega

theorem remainderInt {w : Nat} (x d : BitVec w) : x.srem d = x - d * x.sdiv d := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_sdiv, Int.mul_bmod_bmod, Int.sub_bmod_bmod,
    ← Int.tmod_def, ← BitVec.toInt_srem, BitVec.toInt_bmod_cancel]

/-! Links between these. -/
theorem numberLast {v W M : Nat} (x : BitVec v) : BitVec.ofNat W M * x.setWidth W = x.setWidth W * BitVec.ofNat W M :=
  BitVec.mul_comm ..

theorem numberLastInt {v W M : Nat} (x : BitVec v) : BitVec.ofNat W M * x.signExtend W = x.signExtend W * BitVec.ofNat W M :=
  BitVec.mul_comm ..

theorem highShift (y : BitVec 128) (s : Nat) : ((y >>> 64).setWidth 64) >>> s = (y >>> (64 + s)).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := y.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (by omega)

theorem quotientShift {v : Nat} (x : BitVec v) (d s : Nat) (h : d * 2 ^ s < 2 ^ v) :
    (x / BitVec.ofNat v d) >>> s = x / BitVec.ofNat v (d * 2 ^ s) := by
  have : d ≤ d * 2 ^ s := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_udiv, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

theorem shiftQuotient {v : Nat} (x : BitVec v) (d s : Nat) (h : d * 2 ^ s < 2 ^ v) :
    (x >>> s) / BitVec.ofNat v d = x / BitVec.ofNat v (d * 2 ^ s) := by
  have : d ≤ d * 2 ^ s := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem addNumber' (x : BitVec 32) (m : BitVec 64) :
    ((x.signExtend 64 * m) >>> 32).setWidth 32 + x = ((x.signExtend 64 * (m + 4294967296#64)) >>> 32).setWidth 32 :=
  (BitVec.add_comm ..).trans (addNumber x m)

theorem rounded' {v W : Nat} (x : BitVec v) (M s : Nat)
    (h : v + v ≤ W ∧ 0 < v ∧ M < 2 ^ v ∧ divisor (2 ^ v + M) (v + 1 + s) < 2 ^ v ∧ exact v (2 ^ v + M) (v + 1 + s)) :
    (((x - ((x.setWidth W * BitVec.ofNat W M) >>> v).setWidth v) >>> 1) + ((x.setWidth W * BitVec.ofNat W M) >>> v).setWidth v) >>> s
      = x / BitVec.ofNat v (divisor (2 ^ v + M) (v + 1 + s)) := by
  rw [BitVec.add_comm]; exact rounded x M s h

theorem widen {v u W : Nat} (x : BitVec v) (h : v ≤ u) : (x.setWidth u).setWidth W = x.setWidth W := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))]

theorem negativeDivisor (x : BitVec 32) (N : Nat) (h : 2 ^ 31 < N ∧ N < 2 ^ 32) :
    x.sdiv (BitVec.ofNat 32 N) = -x.sdiv (BitVec.ofNat 32 (2 ^ 32 - N)) := by
  have m : BitVec.ofNat 32 (2 ^ 32 - N) ≠ BitVec.intMin 32 := by
    intro same
    have eq := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, show (BitVec.intMin 32).toNat = 2 ^ 31 by decide] at eq
    omega
  have e : BitVec.ofNat 32 N = -BitVec.ofNat 32 (2 ^ 32 - N) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e, BitVec.sdiv_neg m]

theorem cancelSign (q : BitVec 32) (p : Prop) [Decidable p] :
    (q - if p then 1#32 else 0#32) - (if p then 4294967295#32 else 0#32) = q := by
  split <;> bv_omega

theorem cancelSignNeg (q : BitVec 32) (p : Prop) [Decidable p] :
    (if p then 4294967295#32 else 0#32) - (q - if p then 1#32 else 0#32) = -q := by
  split <;> bv_omega

/-! The same division over numbers. -/
theorem numberDiv {w : Nat} (x : BitVec w) (d : Nat) (h : d < 2 ^ w) :
    BitVec.ofNat w (x.toNat / d) = x / BitVec.ofNat w d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt)]

theorem numberMod {w : Nat} (x : BitVec w) (d : Nat) (h : d < 2 ^ w) :
    BitVec.ofNat w (x.toNat % d) = x % BitVec.ofNat w d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) x.isLt)]

theorem integerDiv {w : Nat} (x : BitVec w) (d : Int) (h : (BitVec.ofInt w d).toInt = d) :
    BitVec.ofInt w (x.toInt.tdiv d) = x.sdiv (BitVec.ofInt w d) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt, h]

theorem integerMod {w : Nat} (x : BitVec w) (d : Int) (h : (BitVec.ofInt w d).toInt = d) :
    BitVec.ofInt w (x.toInt.tmod d) = x.srem (BitVec.ofInt w d) := by
  apply BitVec.eq_of_toInt_eq
  rw [← BitVec.toInt_bmod_cancel (x.srem _), BitVec.toInt_srem, BitVec.toInt_ofInt, h]

/-! One spelling for sums and products with constants. -/
/-- Only for a shift by a number: the bound is decided, and that fails for a variable amount. -/
theorem shiftNumber {w : Nat} (x : BitVec w) (s : Nat) (_ : s ≤ 128) : x <<< s = x * BitVec.ofNat w (2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.shiftLeft_eq]

/-- The bound keeps this from swapping two factors that are both written with `ofNat` for ever. -/
theorem constantLast {w : Nat} (x : BitVec w) (n : Nat) (_ : n < 2 ^ 128) : BitVec.ofNat w n * x = x * BitVec.ofNat w n :=
  BitVec.mul_comm ..

-- Two factors that both start with `ofNat` must not be swapped for ever. Neither `try` nor `first` catches that error.
example (s : Nat) : 1#64 <<< s + 0#64 = 1#64 <<< s := by
  simp (disch := decide +kernel) only [shiftNumber, constantLast, BitVec.add_zero]

theorem addProduct {w : Nat} (x : BitVec w) (n : Nat) : x + x * BitVec.ofNat w n = x * BitVec.ofNat w (n + 1) := by
  rw [BitVec.ofNat_add, BitVec.mul_add, BitVec.add_comm, BitVec.mul_one]

theorem productAdd {w : Nat} (x : BitVec w) (n : Nat) : x * BitVec.ofNat w n + x = x * BitVec.ofNat w (n + 1) := by
  rw [BitVec.add_comm, addProduct]

theorem productSub {w : Nat} (x : BitVec w) (n : Nat) (h : 0 < n) : x * BitVec.ofNat w n - x = x * BitVec.ofNat w (n - 1) := by
  have e := productAdd x (n - 1)
  rw [Nat.sub_add_cancel h] at e
  rw [← e, BitVec.add_sub_cancel]

theorem products {w : Nat} (x : BitVec w) (n m : Nat) :
    x * BitVec.ofNat w n * BitVec.ofNat w m = x * BitVec.ofNat w (n * m) := by
  rw [BitVec.mul_assoc, BitVec.ofNat_mul]

theorem foldRemainder {w : Nat} (x d : BitVec w) : x - x / d * d = x % d := by
  rw [remainder, BitVec.mul_comm]

theorem foldRemainderInt {w : Nat} (x d : BitVec w) : x - x.sdiv d * d = x.srem d := by
  rw [remainderInt, BitVec.mul_comm]

theorem negativeProduct {w : Nat} (x : BitVec w) (n : Nat) (h : 2 ^ (w - 1) < n ∧ n < 2 ^ w) :
    x * BitVec.ofNat w n = -(x * BitVec.ofNat w (2 ^ w - n)) := by
  have pos := Nat.two_pow_pos (w - 1)
  have e : BitVec.ofNat w n = -BitVec.ofNat w (2 ^ w - n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.2,
      Nat.mod_eq_of_lt (a := 2 ^ w - n) (by omega), Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt h.2]
  rw [e, BitVec.mul_neg]

theorem addNegative {w : Nat} (x y : BitVec w) : x + -y = x - y := (BitVec.sub_eq_add_neg x y).symm

theorem negativeAdd {w : Nat} (x y : BitVec w) : -y + x = x - y := by rw [BitVec.add_comm, addNegative]

/-! A field of a register that holds a byte or a halfword. -/
theorem fieldOf (n : Nat) (x : BitVec 64) (r m : Nat) (h : n ≤ 32 ∧ r < n ∧ m + 1 = 2 ^ (n - r)) :
    (x.setWidth 32).rotateRight r &&& BitVec.ofNat 32 m = ((x.setWidth n) >>> r).setWidth 32 := by
  obtain ⟨le, lt, e⟩ := h
  have e : m = 2 ^ (n - r) - 1 := by omega
  subst e
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_rotateRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, Nat.mod_eq_of_lt (show r < 32 by omega)]
  by_cases g : i < n - r
  · have a : i < 32 - r := by omega
    have b : r + i < 32 := by omega
    have c : r + i < n := by omega
    simp [a, b, c, g, hi]
  · have c : ¬ r + i < n := by omega
    simp [c, g]

theorem byteField (x : BitVec 64) (r m : Nat) (h : 8 ≤ 32 ∧ r < 8 ∧ m + 1 = 2 ^ (8 - r)) :
    (x.setWidth 32).rotateRight r &&& BitVec.ofNat 32 m = ((x.setWidth 8) >>> r).setWidth 32 := fieldOf 8 x r m h

theorem halfField (x : BitVec 64) (r m : Nat) (h : 16 ≤ 32 ∧ r < 16 ∧ m + 1 = 2 ^ (16 - r)) :
    (x.setWidth 32).rotateRight r &&& BitVec.ofNat 32 m = ((x.setWidth 16) >>> r).setWidth 32 := fieldOf 16 x r m h

/-- A signed remainder by a power of two keeps the low bits of the amount, and the sign. -/
theorem powerRemainder {w : Nat} (x : BitVec w) (m : Nat)
    (h : m + 1 = 2 ^ (m + 1).log2 ∧ 0 < (m + 1).log2 ∧ (m + 1).log2 < w - 1) :
    (if (-x).toInt < 0 then x &&& BitVec.ofNat w m else -(-x &&& BitVec.ofNat w m)) = x.srem (BitVec.ofNat w (m + 1)) := by
  obtain ⟨e, pos, small⟩ := h
  generalize (m + 1).log2 = s at *
  have top : 2 ^ s < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) small
  have full : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have low (y : BitVec w) : (y &&& BitVec.ofNat w m).toNat = y.toNat % 2 ^ s := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show m = 2 ^ s - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]
  have less (n : Nat) : n % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
  have d : (BitVec.ofNat w (m + 1)).toInt = (2 ^ s : Nat) := by
    rw [e, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have hx := x.isLt
  have xi := BitVec.toInt_eq_toNat_cond x
  have half : 2 ^ (w - 1) % 2 ^ s = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
  have ni := BitVec.toInt_eq_toNat_cond (-x)
  rw [BitVec.toNat_neg] at ni
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, d]
  by_cases neg : x.toInt < 0
  · obtain ⟨n, hn⟩ : ∃ n : Nat, x.toInt = -(n : Int) := ⟨x.toInt.natAbs, by omega⟩
    have nn : (-x).toNat = n := by
      rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega)]; split at xi <;> omega
    rw [hn, Int.neg_tmod, ← Int.ofNat_tmod]
    by_cases edge : n = 2 ^ (w - 1)
    · have xn : x.toNat = 2 ^ (w - 1) := by split at xi <;> omega
      have c : (-x).toInt < 0 := by rw [BitVec.toInt_eq_toNat_cond, nn]; split <;> omega
      rw [ite_eq_left c, BitVec.toInt_eq_toNat_cond, low, xn, edge, half]; simp
    · have c : ¬(-x).toInt < 0 := by rw [BitVec.toInt_eq_toNat_cond, nn]; split <;> omega
      have l := less n
      have t : (-x &&& BitVec.ofNat w m).toInt = (n % 2 ^ s : Nat) := by
        rw [BitVec.toInt_eq_toNat_cond, low, nn]; split <;> omega
      rw [ite_eq_right c, BitVec.toInt_neg, t, Int.bmod_eq_of_le (by omega) (by omega)]
  · have xn : x.toInt = (x.toNat : Int) := by split at xi <;> omega
    have l := less x.toNat
    rw [xn, ← Int.ofNat_tmod]
    by_cases zero : x.toNat = 0
    · have z : x = 0#w := BitVec.eq_of_toNat_eq (by rw [zero]; simp)
      subst z; simp
    · have c : (-x).toInt < 0 := by
        rw [ni, Nat.mod_eq_of_lt (by omega)]; split <;> split at xi <;> omega
      rw [ite_eq_left c, BitVec.toInt_eq_toNat_cond, low]; split <;> omega

end CertiFFI.Card.Entry.CallSafety.DivideValue
