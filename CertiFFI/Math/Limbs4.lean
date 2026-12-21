/- SPDX-License-Identifier: Apache-2.0 -/
module

/-! Generic Layer-B 4x64-bit little-endian limb arithmetic (`BitVec 64` x 4),
constant-time selection/zero-test, carry/borrow chains, 4x4 schoolbook multiply,
and big-endian 32-byte serialization. Zero curve/program constants; zero machine-state
dependencies; standard axioms only. -/

@[expose] public section
namespace CertiFFI.Math.Limbs4
set_option autoImplicit false

private theorem two256_pos : 0 < 2^256 := by decide

/-- 4x64-bit little-endian limb vector (`v[0] + v[1]*2^64 + v[2]*2^128 + v[3]*2^192`). -/
structure Limbs4 where
  d0 : BitVec 64
  d1 : BitVec 64
  d2 : BitVec 64
  d3 : BitVec 64
  deriving DecidableEq, Repr

/-- Natural-number value of a 4x64 little-endian limb vector. -/
def Limbs4.val (a : Limbs4) : Nat :=
  a.d0.toNat + a.d1.toNat * 2^64 + a.d2.toNat * 2^128 + a.d3.toNat * 2^192

theorem Limbs4.val_lt (a : Limbs4) : a.val < 2^256 := by
  unfold Limbs4.val
  have h0 := a.d0.isLt; have h1 := a.d1.isLt; have h2 := a.d2.isLt; have h3 := a.d3.isLt
  omega

/-- Construct `Limbs4` from a natural number (mod `2^256`). -/
def Limbs4.ofNat (n : Nat) : Limbs4 :=
  { d0 := BitVec.ofNat 64 n
    d1 := BitVec.ofNat 64 (n / 2^64)
    d2 := BitVec.ofNat 64 (n / 2^128)
    d3 := BitVec.ofNat 64 (n / 2^192) }

theorem Limbs4.val_ofNat (n : Nat) : (Limbs4.ofNat n).val = n % 2^256 := by
  unfold Limbs4.ofNat Limbs4.val
  simp only [BitVec.toNat_ofNat]
  omega

theorem Limbs4.val_ofNat_lt {n : Nat} (hn : n < 2^256) : (Limbs4.ofNat n).val = n := by
  rw [Limbs4.val_ofNat, Nat.mod_eq_of_lt hn]

theorem Limbs4.eq_of_val_eq {a b : Limbs4} (h : a.val = b.val) : a = b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  simp only [Limbs4.val] at h
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  have e0 : a0 = b0 := BitVec.eq_of_toNat_eq (by omega)
  have e1 : a1 = b1 := BitVec.eq_of_toNat_eq (by omega)
  have e2 : a2 = b2 := BitVec.eq_of_toNat_eq (by omega)
  have e3 : a3 = b3 := BitVec.eq_of_toNat_eq (by omega)
  subst e0; subst e1; subst e2; subst e3; rfl

def Limbs4.zero : Limbs4 := ⟨0#64, 0#64, 0#64, 0#64⟩

theorem Limbs4.zero_val : Limbs4.zero.val = 0 := rfl

theorem two_limbs_val (x y : BitVec 64) :
    (⟨x, y, 0#64, 0#64⟩ : Limbs4).val = x.toNat + y.toNat * 2^64 := by
  unfold Limbs4.val; simp only [BitVec.toNat_ofNat]; omega

/-- Extract quotient and remainder from a 256-bit split `x + y * 2^256 = n`. -/
theorem mod_div_of_split256 {x y n : Nat} (hx : x < 2^256) (h : x + y * 2^256 = n) :
    x = n % 2^256 ∧ y = n / 2^256 := by
  constructor
  · have hmod : (x + y * 2^256) % 2^256 = x := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    rw [h] at hmod; exact hmod.symm
  · have hdiv : (x + y * 2^256) / 2^256 = y := by
      rw [Nat.add_mul_div_right _ _ two256_pos, Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [h] at hdiv; exact hdiv.symm

/-! ### Constant-time bit-mask selection and zero-test -/

def maskSelect64 (r a mask : BitVec 64) : BitVec 64 :=
  (r &&& ~~~mask) ||| (a &&& mask)

theorem maskSelect64_zero (r a : BitVec 64) : maskSelect64 r a 0#64 = r := by
  unfold maskSelect64
  rw [show (~~~0#64 : BitVec 64) = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

theorem maskSelect64_allOnes (r a : BitVec 64) : maskSelect64 r a (-1#64) = a := by
  unfold maskSelect64
  rw [show (-1#64 : BitVec 64) = BitVec.allOnes 64 by decide,
      show (~~~(BitVec.allOnes 64) : BitVec 64) = 0#64 by decide,
      BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]

def cmov (r a : Limbs4) (flag : BitVec 64) : Limbs4 :=
  let mask := 0#64 - (flag &&& 1#64)
  { d0 := maskSelect64 r.d0 a.d0 mask
    d1 := maskSelect64 r.d1 a.d1 mask
    d2 := maskSelect64 r.d2 a.d2 mask
    d3 := maskSelect64 r.d3 a.d3 mask }

theorem cmov_spec (r a : Limbs4) (flag : BitVec 64) :
    cmov r a flag = if (flag &&& 1#64) = 1#64 then a else r := by
  unfold cmov
  have hbit : (flag &&& 1#64) = 0#64 ∨ (flag &&& 1#64) = 1#64 := by
    cases h0 : flag[0]
    · left
      apply BitVec.eq_of_getElem_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [h0]
      · simp [hi0]
    · right
      apply BitVec.eq_of_getElem_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [h0]
      · simp [hi0]
  rcases hbit with h0 | h1
  · simp only [h0, show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte,
      show (0#64 : BitVec 64) - 0#64 = 0#64 by decide, maskSelect64_zero]
  · simp only [h1, ↓reduceIte, show (0#64 : BitVec 64) - 1#64 = -1#64 by decide,
      maskSelect64_allOnes]

def ctU64IsZero (x : BitVec 64) : BitVec 64 :=
  (~~~(x ||| (0#64 - x))) >>> 63

theorem ctU64IsZero_spec (x : BitVec 64) :
    ctU64IsZero x = if x = 0#64 then 1#64 else 0#64 := by
  unfold ctU64IsZero
  by_cases h : x = 0#64
  · subst h; decide
  · simp only [h, ↓reduceIte]
    have hxpos : 0 < x.toNat := by
      have : x.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
      omega
    have hxlt := x.isLt
    have hmsb : x[63] = true ∨ (-x)[63] = true := by
      by_cases hhi : x.toNat ≥ 2^63
      · left
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        simp [show x.toNat / 2^63 % 2 = 1 by omega]
      · right
        have hneg : (-x).toNat = 2^64 - x.toNat := by
          rw [BitVec.toNat_neg]; simp; omega
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, hneg]
        simp [show (2^64 - x.toNat) / 2^63 % 2 = 1 by omega]
    apply BitVec.eq_of_getElem_eq; intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [BitVec.getElem_ushiftRight, BitVec.zero_sub, BitVec.getElem_zero, Nat.add_zero]
      rcases hmsb with h1 | h2
      · simp [h1]
      · simp [h2]
    · simp only [BitVec.getElem_ushiftRight, BitVec.getElem_zero, BitVec.getLsbD_not,
        BitVec.getLsbD_or, BitVec.zero_sub]
      simp [show ¬(63 + i < 64) by omega]

theorem or4_eq_zero_iff (a b c d : BitVec 64) :
    (a ||| b ||| c ||| d) = 0#64 ↔ a = 0#64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = 0#64 := by
  constructor
  · intro h
    have hbit : ∀ (i : Nat) (hi : i < 64),
        a[i] = false ∧ b[i] = false ∧ c[i] = false ∧ d[i] = false := by
      intro i hi
      have := congrArg (fun v : BitVec 64 => v[i]) h
      simp at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
    refine ⟨BitVec.eq_of_getElem_eq fun i hi => by simp [(hbit i hi).1],
            BitVec.eq_of_getElem_eq fun i hi => by simp [(hbit i hi).2.1],
            BitVec.eq_of_getElem_eq fun i hi => by simp [(hbit i hi).2.2.1],
            BitVec.eq_of_getElem_eq fun i hi => by simp [(hbit i hi).2.2.2]⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; decide

def isZero (a : Limbs4) : BitVec 64 :=
  ctU64IsZero (a.d0 ||| a.d1 ||| a.d2 ||| a.d3)

theorem isZero_spec (a : Limbs4) :
    isZero a = if a.val = 0 then 1#64 else 0#64 := by
  unfold isZero
  rw [ctU64IsZero_spec]
  have hiff : (a.d0 ||| a.d1 ||| a.d2 ||| a.d3) = 0#64 ↔ a.val = 0 := by
    rw [or4_eq_zero_iff]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩; unfold Limbs4.val; simp [h0, h1, h2, h3]
    · intro h; unfold Limbs4.val at h
      exact ⟨BitVec.eq_of_toNat_eq (by simp; omega), BitVec.eq_of_toNat_eq (by simp; omega),
             BitVec.eq_of_toNat_eq (by simp; omega), BitVec.eq_of_toNat_eq (by simp; omega)⟩
  by_cases hz : a.val = 0
  · simp [hz, hiff.mpr hz]
  · have hne : (a.d0 ||| a.d1 ||| a.d2 ||| a.d3) ≠ 0#64 := fun h => hz (hiff.mp h)
    simp [hz, hne]

/-! ### 64-bit carry/borrow steps and 4-limb chains -/

def adc64 (a b : BitVec 64) (c : Nat) : BitVec 64 × Nat :=
  let s := a.toNat + b.toNat + c
  (BitVec.ofNat 64 s, s / 2^64)

theorem adc64_val (a b : BitVec 64) (c : Nat) :
    (adc64 a b c).1.toNat + (adc64 a b c).2 * 2^64 = a.toNat + b.toNat + c := by
  unfold adc64
  simp only [BitVec.toNat_ofNat]
  rw [Nat.add_comm, Nat.mul_comm]
  exact Nat.div_add_mod _ (2^64)

theorem adc64_cout_le (a b : BitVec 64) {c : Nat} (hc : c ≤ 1) :
    (adc64 a b c).2 ≤ 1 := by
  unfold adc64
  have ha := a.isLt; have hb := b.isLt
  have hlt : a.toNat + b.toNat + c < 2^64 * 2 := by omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

def sbb64 (a b : BitVec 64) (bw : Nat) : BitVec 64 × Nat :=
  if a.toNat < b.toNat + bw then
    (BitVec.ofNat 64 (a.toNat + 2^64 - b.toNat - bw), 1)
  else
    (BitVec.ofNat 64 (a.toNat - b.toNat - bw), 0)

theorem sbb64_val (a b : BitVec 64) {bw : Nat} (hbw : bw ≤ 1) :
    (sbb64 a b bw).1.toNat + b.toNat + bw = a.toNat + (sbb64 a b bw).2 * 2^64 := by
  unfold sbb64
  have ha := a.isLt; have hb := b.isLt
  split
  · rename_i hlt
    simp only [BitVec.toNat_ofNat]
    have h1 : a.toNat + 2^64 - b.toNat - bw < 2^64 := by omega
    rw [Nat.mod_eq_of_lt h1]; omega
  · rename_i hge
    simp only [BitVec.toNat_ofNat]
    have h1 : a.toNat - b.toNat - bw < 2^64 := by omega
    rw [Nat.mod_eq_of_lt h1]; omega

theorem sbb64_bw_le (a b : BitVec 64) (bw : Nat) : (sbb64 a b bw).2 ≤ 1 := by
  unfold sbb64; split <;> simp

def add4 (a b : Limbs4) : Limbs4 × Nat :=
  let (s0, c0) := adc64 a.d0 b.d0 0
  let (s1, c1) := adc64 a.d1 b.d1 c0
  let (s2, c2) := adc64 a.d2 b.d2 c1
  let (s3, c3) := adc64 a.d3 b.d3 c2
  (⟨s0, s1, s2, s3⟩, c3)

theorem add4_val (a b : Limbs4) :
    (add4 a b).1.val + (add4 a b).2 * 2^256 = a.val + b.val := by
  unfold add4 Limbs4.val
  have h0 := adc64_val a.d0 b.d0 0
  have h1 := adc64_val a.d1 b.d1 (adc64 a.d0 b.d0 0).2
  have h2 := adc64_val a.d2 b.d2 (adc64 a.d1 b.d1 (adc64 a.d0 b.d0 0).2).2
  have h3 := adc64_val a.d3 b.d3 (adc64 a.d2 b.d2 (adc64 a.d1 b.d1 (adc64 a.d0 b.d0 0).2).2).2
  dsimp only
  omega

theorem add4_cout_le (a b : Limbs4) : (add4 a b).2 ≤ 1 := by
  unfold add4
  exact adc64_cout_le _ _ (adc64_cout_le _ _ (adc64_cout_le _ _ (adc64_cout_le _ _ (Nat.zero_le 1))))

theorem add4_eq_ofNat (a b : Limbs4) :
    (add4 a b).1 = Limbs4.ofNat (a.val + b.val) ∧
    (add4 a b).2 = if a.val + b.val ≥ 2^256 then 1 else 0 := by
  have hv := add4_val a b
  have hc := add4_cout_le a b
  have hlt := (add4 a b).1.val_lt
  constructor
  · apply Limbs4.eq_of_val_eq
    rw [Limbs4.val_ofNat]
    omega
  · split <;> omega

def sub4 (a b : Limbs4) : Limbs4 × Nat :=
  let (d0, b0) := sbb64 a.d0 b.d0 0
  let (d1, b1) := sbb64 a.d1 b.d1 b0
  let (d2, b2) := sbb64 a.d2 b.d2 b1
  let (d3, b3) := sbb64 a.d3 b.d3 b2
  (⟨d0, d1, d2, d3⟩, b3)

theorem sub4_val (a b : Limbs4) :
    (sub4 a b).1.val + b.val = a.val + (sub4 a b).2 * 2^256 := by
  unfold sub4 Limbs4.val
  have h0 := sbb64_val a.d0 b.d0 (Nat.zero_le 1)
  have h1 := sbb64_val a.d1 b.d1 (sbb64_bw_le a.d0 b.d0 0)
  have h2 := sbb64_val a.d2 b.d2 (sbb64_bw_le a.d1 b.d1 (sbb64 a.d0 b.d0 0).2)
  have h3 := sbb64_val a.d3 b.d3 (sbb64_bw_le a.d2 b.d2 (sbb64 a.d1 b.d1 (sbb64 a.d0 b.d0 0).2).2)
  dsimp only
  omega

theorem sub4_bw_le (a b : Limbs4) : (sub4 a b).2 ≤ 1 := by
  unfold sub4; exact sbb64_bw_le _ _ _

theorem sub4_eq_ofNat (a b : Limbs4) :
    (sub4 a b).1 = Limbs4.ofNat (if a.val < b.val then a.val + 2^256 - b.val else a.val - b.val) ∧
    (sub4 a b).2 = if a.val < b.val then 1 else 0 := by
  have hv := sub4_val a b
  have hbw := sub4_bw_le a b
  have hlt := (sub4 a b).1.val_lt
  have ha := a.val_lt; have hb := b.val_lt
  constructor
  · apply Limbs4.eq_of_val_eq
    rw [Limbs4.val_ofNat]
    split <;> omega
  · split <;> omega

def add4C (a : Limbs4) (k : BitVec 64) : Limbs4 × Nat :=
  add4 a ⟨k, 0#64, 0#64, 0#64⟩

theorem add4C_val (a : Limbs4) (k : BitVec 64) :
    (add4C a k).1.val + (add4C a k).2 * 2^256 = a.val + k.toNat := by
  unfold add4C
  have h := add4_val a ⟨k, 0#64, 0#64, 0#64⟩
  simp only [Limbs4.val, BitVec.toNat_ofNat] at h ⊢
  omega

theorem add4C_eq_ofNat (a : Limbs4) (k : BitVec 64) :
    (add4C a k).1 = Limbs4.ofNat (a.val + k.toNat) := by
  apply Limbs4.eq_of_val_eq
  rw [Limbs4.val_ofNat]
  exact (mod_div_of_split256 (add4C a k).1.val_lt (add4C_val a k)).1

def sub4C (a : Limbs4) (k : BitVec 64) : Limbs4 × Nat :=
  sub4 a ⟨k, 0#64, 0#64, 0#64⟩

theorem sub4C_val (a : Limbs4) (k : BitVec 64) :
    (sub4C a k).1.val + k.toNat = a.val + (sub4C a k).2 * 2^256 := by
  unfold sub4C
  have h := sub4_val a ⟨k, 0#64, 0#64, 0#64⟩
  simp only [Limbs4.val, BitVec.toNat_ofNat] at h ⊢
  omega

/-! ### 64x64 -> 128-bit multiply and 4x4 schoolbook multiply -/

def mul64 (x y : BitVec 64) : BitVec 64 := x * y
def umulh64 (x y : BitVec 64) : BitVec 64 := BitVec.ofNat 64 ((x.toNat * y.toNat) / 2^64)

theorem mul64_split (x y : BitVec 64) :
    (mul64 x y).toNat + (umulh64 x y).toNat * 2^64 = x.toNat * y.toNat := by
  unfold mul64 umulh64
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hlt : (x.toNat * y.toNat) / 2^64 < 2^64 := by
    have hx := x.isLt; have hy := y.isLt
    have hprod : x.toNat * y.toNat < 2^64 * 2^64 := Nat.mul_lt_mul_of_lt_of_lt hx hy
    exact Nat.div_lt_of_lt_mul hprod
  rw [Nat.mod_eq_of_lt hlt, Nat.add_comm, Nat.mul_comm]
  exact Nat.div_add_mod _ (2^64)

def mac64 (acc x y carry : BitVec 64) : BitVec 64 × BitVec 64 :=
  let prod := x.toNat * y.toNat + acc.toNat + carry.toNat
  (BitVec.ofNat 64 prod, BitVec.ofNat 64 (prod / 2^64))

theorem mac64_val (acc x y carry : BitVec 64) :
    (mac64 acc x y carry).1.toNat + (mac64 acc x y carry).2.toNat * 2^64 =
      acc.toNat + x.toNat * y.toNat + carry.toNat := by
  unfold mac64
  simp only [BitVec.toNat_ofNat]
  have hlt : (x.toNat * y.toNat + acc.toNat + carry.toNat) / 2^64 < 2^64 := by
    have ha := acc.isLt; have hx := x.isLt; have hy := y.isLt; have hc := carry.isLt
    have hxy : x.toNat * y.toNat ≤ (2^64 - 1) * (2^64 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)
    have hsum : x.toNat * y.toNat + acc.toNat + carry.toNat < 2^64 * 2^64 := by
      have h1 : (2^64 - 1) * (2^64 - 1) + (2^64 - 1) + (2^64 - 1) < 2^64 * 2^64 := by decide
      omega
    exact Nat.div_lt_of_lt_mul hsum
  rw [Nat.mod_eq_of_lt hlt]
  have hdiv : (x.toNat * y.toNat + acc.toNat + carry.toNat) % 2^64 +
      (x.toNat * y.toNat + acc.toNat + carry.toNat) / 2^64 * 2^64 =
      x.toNat * y.toNat + acc.toNat + carry.toNat := by
    rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod _ (2^64)
  omega

def mulAdd1x4 (ai : BitVec 64) (b acc : Limbs4) : Limbs4 × BitVec 64 :=
  let (r0, c0) := mac64 acc.d0 ai b.d0 0#64
  let (r1, c1) := mac64 acc.d1 ai b.d1 c0
  let (r2, c2) := mac64 acc.d2 ai b.d2 c1
  let (r3, c3) := mac64 acc.d3 ai b.d3 c2
  (⟨r0, r1, r2, r3⟩, c3)

theorem mulAdd1x4_val (ai : BitVec 64) (b acc : Limbs4) :
    (mulAdd1x4 ai b acc).1.val + (mulAdd1x4 ai b acc).2.toNat * 2^256 =
      acc.val + ai.toNat * b.val := by
  unfold mulAdd1x4 Limbs4.val
  have h0 := mac64_val acc.d0 ai b.d0 0#64
  have h1 := mac64_val acc.d1 ai b.d1 (mac64 acc.d0 ai b.d0 0#64).2
  have h2 := mac64_val acc.d2 ai b.d2 (mac64 acc.d1 ai b.d1 (mac64 acc.d0 ai b.d0 0#64).2).2
  have h3 := mac64_val acc.d3 ai b.d3
    (mac64 acc.d2 ai b.d2 (mac64 acc.d1 ai b.d1 (mac64 acc.d0 ai b.d0 0#64).2).2).2
  simp only [BitVec.toNat_ofNat] at h0
  dsimp only
  have hdist : ai.toNat * (b.d0.toNat + b.d1.toNat * 2^64 + b.d2.toNat * 2^128 + b.d3.toNat * 2^192) =
      ai.toNat * b.d0.toNat + ai.toNat * b.d1.toNat * 2^64 +
      ai.toNat * b.d2.toNat * 2^128 + ai.toNat * b.d3.toNat * 2^192 := by
    simp only [Nat.mul_add, Nat.mul_assoc]
  rw [hdist]
  omega

def mul4x4Step (ai : BitVec 64) (b acc : Limbs4) : BitVec 64 × Limbs4 :=
  let r := mulAdd1x4 ai b acc
  (r.1.d0, ⟨r.1.d1, r.1.d2, r.1.d3, r.2⟩)

theorem mul4x4Step_val (ai : BitVec 64) (b acc : Limbs4) :
    (mul4x4Step ai b acc).1.toNat + (mul4x4Step ai b acc).2.val * 2^64 =
      acc.val + ai.toNat * b.val := by
  unfold mul4x4Step
  have h := mulAdd1x4_val ai b acc
  simp only [Limbs4.val] at h ⊢
  omega

def mul4x4 (a b : Limbs4) : Limbs4 × Limbs4 :=
  let s0 := mul4x4Step a.d0 b Limbs4.zero
  let s1 := mul4x4Step a.d1 b s0.2
  let s2 := mul4x4Step a.d2 b s1.2
  let s3 := mul4x4Step a.d3 b s2.2
  (⟨s0.1, s1.1, s2.1, s3.1⟩, s3.2)

theorem mul4x4_val (a b : Limbs4) :
    (mul4x4 a b).1.val + (mul4x4 a b).2.val * 2^256 = a.val * b.val := by
  let s0 := mul4x4Step a.d0 b Limbs4.zero
  let s1 := mul4x4Step a.d1 b s0.2
  let s2 := mul4x4Step a.d2 b s1.2
  let s3 := mul4x4Step a.d3 b s2.2
  have h0 : s0.1.toNat + s0.2.val * 2^64 = a.d0.toNat * b.val := by
    have := mul4x4Step_val a.d0 b Limbs4.zero
    rw [Limbs4.zero_val, Nat.zero_add] at this; exact this
  have h1 : s1.1.toNat + s1.2.val * 2^64 = s0.2.val + a.d1.toNat * b.val :=
    mul4x4Step_val a.d1 b s0.2
  have h2 : s2.1.toNat + s2.2.val * 2^64 = s1.2.val + a.d2.toNat * b.val :=
    mul4x4Step_val a.d2 b s1.2
  have h3 : s3.1.toNat + s3.2.val * 2^64 = s2.2.val + a.d3.toNat * b.val :=
    mul4x4Step_val a.d3 b s2.2
  have e3 : s3.1.toNat * 2^192 + s3.2.val * 2^256 = s2.2.val * 2^192 + a.d3.toNat * b.val * 2^192 := by
    have := congrArg (· * 2^192) h3
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc s3.2.val, ← Nat.pow_add] at this
    exact this
  have e2 : s2.1.toNat * 2^128 + s2.2.val * 2^192 = s1.2.val * 2^128 + a.d2.toNat * b.val * 2^128 := by
    have := congrArg (· * 2^128) h2
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc s2.2.val, ← Nat.pow_add] at this
    exact this
  have e1 : s1.1.toNat * 2^64 + s1.2.val * 2^128 = s0.2.val * 2^64 + a.d1.toNat * b.val * 2^64 := by
    have := congrArg (· * 2^64) h1
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc s1.2.val, ← Nat.pow_add] at this
    exact this
  have hdist : a.val * b.val =
      a.d0.toNat * b.val + a.d1.toNat * b.val * 2^64 +
      a.d2.toNat * b.val * 2^128 + a.d3.toNat * b.val * 2^192 := by
    change (a.d0.toNat + a.d1.toNat * 2^64 + a.d2.toNat * 2^128 + a.d3.toNat * 2^192) * b.val = _
    simp only [Nat.add_mul, Nat.mul_right_comm _ (2^64) b.val,
               Nat.mul_right_comm _ (2^128) b.val, Nat.mul_right_comm _ (2^192) b.val]
  rw [hdist]
  change s0.1.toNat + s1.1.toNat * 2^64 + s2.1.toNat * 2^128 + s3.1.toNat * 2^192 + s3.2.val * 2^256 = _
  rw [Nat.add_assoc (s0.1.toNat + s1.1.toNat * 2^64 + s2.1.toNat * 2^128), e3,
      ← Nat.add_assoc (s0.1.toNat + s1.1.toNat * 2^64 + s2.1.toNat * 2^128),
      Nat.add_assoc (s0.1.toNat + s1.1.toNat * 2^64) (s2.1.toNat * 2^128), e2,
      ← Nat.add_assoc (s0.1.toNat + s1.1.toNat * 2^64),
      Nat.add_assoc s0.1.toNat (s1.1.toNat * 2^64), e1,
      ← Nat.add_assoc s0.1.toNat, h0]

/-! ### Big-endian 32-byte serialization -/

def be64OfBytes (b : Nat → BitVec 8) (off : Nat) : BitVec 64 :=
  (BitVec.setWidth 64 (b (off + 0)) <<< 56) |||
  (BitVec.setWidth 64 (b (off + 1)) <<< 48) |||
  (BitVec.setWidth 64 (b (off + 2)) <<< 40) |||
  (BitVec.setWidth 64 (b (off + 3)) <<< 32) |||
  (BitVec.setWidth 64 (b (off + 4)) <<< 24) |||
  (BitVec.setWidth 64 (b (off + 5)) <<< 16) |||
  (BitVec.setWidth 64 (b (off + 6)) <<< 8)  |||
   BitVec.setWidth 64 (b (off + 7))

def fromBytes4 (b : Nat → BitVec 8) : Limbs4 :=
  { d0 := be64OfBytes b 24
    d1 := be64OfBytes b 16
    d2 := be64OfBytes b 8
    d3 := be64OfBytes b 0 }

def toBytes4 (a : Limbs4) (i : Nat) : BitVec 8 :=
  let limb :=
    if i < 8 then a.d3
    else if i < 16 then a.d2
    else if i < 24 then a.d1
    else a.d0
  BitVec.setWidth 8 (limb >>> (8 * (7 - (i % 8))))

private theorem getElem_byte_pack (v : BitVec 64) (k i : Nat) (_hk : k < 8) (hi : i < 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> (8 * k))) <<< (8 * k))[i] =
      if 8 * k ≤ i ∧ i < 8 * k + 8 then v[i] else false := by
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  by_cases h1 : 8 * k ≤ i
  · by_cases h2 : i < 8 * k + 8
    · have hlt : i - 8 * k < 8 := by omega
      have heq : 8 * k + (i - 8 * k) = i := by omega
      simp [h1, h2, show ¬(i < 8 * k) by omega, hlt,
        BitVec.getLsbD_ushiftRight, heq, BitVec.getLsbD_eq_getElem hi]
    · simp [h1, h2, show ¬(i - 8 * k < 8) by omega]
  · simp [h1]

theorem be64OfBytes_eq_pack (v : BitVec 64) (off : Nat) (hoff : off % 8 = 0) :
    be64OfBytes (fun j => BitVec.setWidth 8 (v >>> (8 * (7 - j % 8)))) off = v := by
  have hm : ∀ r < 8, (off + r) % 8 = r := fun r hr => by omega
  unfold be64OfBytes; dsimp only
  rw [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide),
      hm 4 (by decide), hm 5 (by decide), hm 6 (by decide), hm 7 (by decide)]
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_or]
  have h7 := getElem_byte_pack v 7 i (by decide) hi
  have h6 := getElem_byte_pack v 6 i (by decide) hi
  have h5 := getElem_byte_pack v 5 i (by decide) hi
  have h4 := getElem_byte_pack v 4 i (by decide) hi
  have h3 := getElem_byte_pack v 3 i (by decide) hi
  have h2 := getElem_byte_pack v 2 i (by decide) hi
  have h1 := getElem_byte_pack v 1 i (by decide) hi
  have h0 : (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> 0)))[i] =
      if i < 8 then v[i] else false := by
    simp only [BitVec.getElem_setWidth]
    by_cases hlt : i < 8
    · simp [hlt, BitVec.getLsbD_eq_getElem hi]
    · simp [hlt]
  change (((((((
      (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> (8 * 7))) <<< (8 * 7))[i] ||
      (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> (8 * 6))) <<< (8 * 6))[i]) ||
      (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> (8 * 5))) <<< (8 * 5))[i]) ||
      (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> (8 * 4))) <<< (8 * 4))[i]) ||
      (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> (8 * 3))) <<< (8 * 3))[i]) ||
      (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> (8 * 2))) <<< (8 * 2))[i]) ||
      (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> (8 * 1))) <<< (8 * 1))[i]) ||
      (BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> 0)))[i]) = v[i]
  rw [h7, h6, h5, h4, h3, h2, h1, h0]
  by_cases c0 : i < 8
  · simp [c0, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega]
  · by_cases c1 : i < 16
    · simp [c0, c1, show 8 ≤ i by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
            show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
            show ¬(56 ≤ i) by omega]
    · by_cases c2 : i < 24
      · simp [c0, c1, c2, show 16 ≤ i by omega, show ¬(24 ≤ i) by omega,
              show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
              show ¬(56 ≤ i) by omega]
      · by_cases c3 : i < 32
        · simp [c0, c1, c2, c3, show 24 ≤ i by omega, show ¬(32 ≤ i) by omega,
                show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
        · by_cases c4 : i < 40
          · simp [c0, c1, c2, c3, c4, show 32 ≤ i by omega, show ¬(40 ≤ i) by omega,
                  show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
          · by_cases c5 : i < 48
            · simp [c0, c1, c2, c3, c4, c5, show 40 ≤ i by omega, show ¬(48 ≤ i) by omega,
                    show ¬(56 ≤ i) by omega]
            · by_cases c6 : i < 56
              · simp [c0, c1, c2, c3, c4, c5, c6, show 48 ≤ i by omega, show ¬(56 ≤ i) by omega]
              · simp [c0, c1, c2, c3, c4, c5, c6, show 56 ≤ i by omega, hi]

theorem be64OfBytes_congr (f g : Nat → BitVec 8) (off : Nat)
    (h : ∀ r < 8, f (off + r) = g (off + r)) :
    be64OfBytes f off = be64OfBytes g off := by
  unfold be64OfBytes
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem fromBytes4_toBytes4 (a : Limbs4) : fromBytes4 (toBytes4 a) = a := by
  unfold fromBytes4 toBytes4
  have h3 : be64OfBytes (fun j => BitVec.setWidth 8
      ((if j < 8 then a.d3 else if j < 16 then a.d2 else if j < 24 then a.d1 else a.d0) >>>
        (8 * (7 - j % 8)))) 0 = a.d3 := by
    rw [be64OfBytes_congr _ (fun j => BitVec.setWidth 8 (a.d3 >>> (8 * (7 - j % 8)))) 0
          (fun r hr => by simp [hr])]
    exact be64OfBytes_eq_pack a.d3 0 rfl
  have h2 : be64OfBytes (fun j => BitVec.setWidth 8
      ((if j < 8 then a.d3 else if j < 16 then a.d2 else if j < 24 then a.d1 else a.d0) >>>
        (8 * (7 - j % 8)))) 8 = a.d2 := by
    rw [be64OfBytes_congr _ (fun j => BitVec.setWidth 8 (a.d2 >>> (8 * (7 - j % 8)))) 8
          (fun r hr => by simp [show ¬(8 + r < 8) by omega, show 8 + r < 16 by omega])]
    exact be64OfBytes_eq_pack a.d2 8 rfl
  have h1 : be64OfBytes (fun j => BitVec.setWidth 8
      ((if j < 8 then a.d3 else if j < 16 then a.d2 else if j < 24 then a.d1 else a.d0) >>>
        (8 * (7 - j % 8)))) 16 = a.d1 := by
    rw [be64OfBytes_congr _ (fun j => BitVec.setWidth 8 (a.d1 >>> (8 * (7 - j % 8)))) 16
          (fun r hr => by simp [show ¬(16 + r < 8) by omega, show ¬(16 + r < 16) by omega,
                                show 16 + r < 24 by omega])]
    exact be64OfBytes_eq_pack a.d1 16 rfl
  have h0 : be64OfBytes (fun j => BitVec.setWidth 8
      ((if j < 8 then a.d3 else if j < 16 then a.d2 else if j < 24 then a.d1 else a.d0) >>>
        (8 * (7 - j % 8)))) 24 = a.d0 := by
    rw [be64OfBytes_congr _ (fun j => BitVec.setWidth 8 (a.d0 >>> (8 * (7 - j % 8)))) 24
          (fun r hr => by simp [show ¬(24 + r < 8) by omega, show ¬(24 + r < 16) by omega,
                                show ¬(24 + r < 24) by omega])]
    exact be64OfBytes_eq_pack a.d0 24 rfl
  rw [h0, h1, h2, h3]

end CertiFFI.Math.Limbs4
end
