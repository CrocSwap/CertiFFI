/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Math.Limbs4

/-! Generic Layer-B constant-time 256-bit pseudo-Mersenne modular arithmetic
mod `p = 2^256 - c` for any `0 < c < 2^34` (parameterized; zero curve-specific constants).
Covers canonical reduction, zero-test, add, sub, neg, 3-stage 512-bit fold, limb-level
4x4 schoolbook multiply + fold, repeated squaring, and BE 32-byte roundtrip. -/

@[expose] public section
namespace CertiFFI.Math.PseudoMersenne256
open CertiFFI.Math.Limbs4
set_option autoImplicit false

/-- Modulus `p = 2^256 - c`. -/
def modulus (c : Nat) : Nat := 2^256 - c

/-- Canonical representative invariant: `0 ≤ a.val < 2^256 - c`. -/
def Canonical (c : Nat) (a : Limbs4) : Prop := a.val < modulus c

theorem modulus_add_c {c : Nat} (hc : c < 2^34) : modulus c + c = 2^256 := by
  unfold modulus; omega

theorem modulus_pos {c : Nat} (hc : c < 2^34) : 0 < modulus c := by
  unfold modulus; omega

theorem c_lt_modulus {c : Nat} (hc : c < 2^34) : c < modulus c := by
  unfold modulus; omega

theorem two256_mod_modulus {c : Nat} (hc : c < 2^34) : 2^256 % modulus c = c := by
  have h1 : 2^256 = c + modulus c := by have := modulus_add_c hc; omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (c_lt_modulus hc)]

theorem add_mul_two256_mod {c : Nat} (hc : c < 2^34) (a b : Nat) :
    (a + b * 2^256) % modulus c = (a + b * c) % modulus c := by
  have h1 : (b * 2^256) % modulus c = (b * c) % modulus c := by
    rw [Nat.mul_mod b (2^256), Nat.mul_mod b c, two256_mod_modulus hc,
        Nat.mod_eq_of_lt (c_lt_modulus hc)]
  rw [Nat.add_mod, h1, ← Nat.add_mod]

/-! ### Constant-time canonical reduction & zero-test -/

def norm (c : Nat) (r : Limbs4) : Limbs4 :=
  let sum := r.val + c
  let carry : BitVec 64 := if sum ≥ 2^256 then 1#64 else 0#64
  cmov r (Limbs4.ofNat sum) carry

theorem norm_val {c : Nat} (hc : c < 2^34) (r : Limbs4) :
    (norm c r).val = r.val % modulus c := by
  unfold norm
  have hlt := r.val_lt
  have hpc := modulus_add_c hc
  have hcm := c_lt_modulus hc
  by_cases h : r.val + c ≥ 2^256
  · simp only [h, ↓reduceIte, cmov_spec, show (1#64 &&& 1#64) = 1#64 by decide]
    rw [Limbs4.val_ofNat]
    have hsub : (r.val + c) % 2^256 = r.val - modulus c := by omega
    have hlt2 : r.val - modulus c < modulus c := by omega
    rw [hsub]
    have hmod : r.val % modulus c = (r.val - modulus c) % modulus c := by
      have h1 : (r.val - modulus c + modulus c) % modulus c = (r.val - modulus c) % modulus c :=
        Nat.add_mod_right _ _
      have h2 : r.val - modulus c + modulus c = r.val := by omega
      rw [h2] at h1; exact h1
    rw [hmod, Nat.mod_eq_of_lt hlt2]
  · simp only [h, ↓reduceIte, cmov_spec, show (0#64 &&& 1#64) ≠ 1#64 by decide]
    have hltp : r.val < modulus c := by omega
    exact (Nat.mod_eq_of_lt hltp).symm

theorem norm_canonical {c : Nat} (hc : c < 2^34) (r : Limbs4) : Canonical c (norm c r) := by
  unfold Canonical; rw [norm_val hc]; exact Nat.mod_lt _ (modulus_pos hc)

def isZeroMod (c : Nat) (a : Limbs4) : BitVec 64 := isZero (norm c a)

theorem isZeroMod_spec {c : Nat} (hc : c < 2^34) (a : Limbs4) :
    isZeroMod c a = if a.val % modulus c = 0 then 1#64 else 0#64 := by
  unfold isZeroMod
  rw [isZero_spec, norm_val hc]

/-! ### Field addition, subtraction, negation -/

def addMod (c : Nat) (a b : Limbs4) : Limbs4 :=
  let s := a.val + b.val
  let u := (s % 2^256) + if s ≥ 2^256 then c else 0
  norm c (Limbs4.ofNat u)

theorem addMod_val {c : Nat} (hc : c < 2^34) {a b : Limbs4}
    (ha : Canonical c a) (hb : Canonical c b) :
    (addMod c a b).val = (a.val + b.val) % modulus c := by
  unfold addMod
  rw [norm_val hc, Limbs4.val_ofNat]
  unfold Canonical at ha hb
  have hpc := modulus_add_c hc
  split
  · rename_i hge
    have hlt : (a.val + b.val) % 2^256 + c < 2^256 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : (a.val + b.val) % 2^256 + c = a.val + b.val - modulus c := by omega
    rw [heq]
    have h1 : (a.val + b.val - modulus c + modulus c) % modulus c =
        (a.val + b.val - modulus c) % modulus c := Nat.add_mod_right _ _
    have h2 : a.val + b.val - modulus c + modulus c = a.val + b.val := by omega
    rw [h2] at h1; exact h1.symm
  · rename_i hlt
    rw [Nat.add_zero]
    have hlt1 : a.val + b.val < 2^256 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt1]

theorem addMod_canonical {c : Nat} (hc : c < 2^34) (a b : Limbs4) :
    Canonical c (addMod c a b) := norm_canonical hc _

def subMod (c : Nat) (a b : Limbs4) : Limbs4 :=
  let u := if a.val < b.val then a.val + 2^256 - b.val - c else a.val - b.val
  norm c (Limbs4.ofNat u)

theorem subMod_val {c : Nat} (hc : c < 2^34) {a b : Limbs4}
    (ha : Canonical c a) (hb : Canonical c b) :
    (subMod c a b).val = (a.val + modulus c - b.val) % modulus c := by
  unfold subMod
  rw [norm_val hc, Limbs4.val_ofNat]
  unfold Canonical at ha hb
  have hpc := modulus_add_c hc
  split
  · rename_i hbw
    have heq : a.val + 2^256 - b.val - c = a.val + modulus c - b.val := by omega
    have hlt : a.val + modulus c - b.val < 2^256 := by omega
    rw [heq, Nat.mod_eq_of_lt hlt]
  · rename_i hbw
    have hlt : a.val - b.val < 2^256 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : (a.val - b.val + modulus c) % modulus c = (a.val - b.val) % modulus c :=
      Nat.add_mod_right _ _
    have h2 : a.val - b.val + modulus c = a.val + modulus c - b.val := by omega
    rw [h2] at h1; exact h1.symm

theorem subMod_canonical {c : Nat} (hc : c < 2^34) (a b : Limbs4) :
    Canonical c (subMod c a b) := norm_canonical hc _

def negMod (c : Nat) (a : Limbs4) : Limbs4 := subMod c Limbs4.zero a

theorem negMod_val {c : Nat} (hc : c < 2^34) {a : Limbs4} (ha : Canonical c a) :
    (negMod c a).val = (modulus c - a.val) % modulus c := by
  unfold negMod
  have hz : Canonical c Limbs4.zero := modulus_pos hc
  rw [subMod_val hc hz ha, Limbs4.zero_val, Nat.zero_add]

theorem negMod_canonical {c : Nat} (hc : c < 2^34) (a : Limbs4) :
    Canonical c (negMod c a) := subMod_canonical hc _ _

/-! ### 3-stage 512-bit reduction, multiplication, squaring, and limb-level bridge -/

def reduce512 (c lo hi : Nat) : Limbs4 :=
  let m := lo + hi * c
  let m2 := m % 2^256 + m / 2^256 * c
  let u := m2 % 2^256 + if m2 / 2^256 = 0 then 0 else c
  norm c (Limbs4.ofNat u)

theorem reduce512_val {c lo hi : Nat} (hc : c < 2^34) (hlo : lo < 2^256) (hhi : hi < 2^256) :
    (reduce512 c lo hi).val = (lo + hi * 2^256) % modulus c := by
  unfold reduce512
  rw [norm_val hc, Limbs4.val_ofNat]
  let m := lo + hi * c
  have hm_mod : m % modulus c = (lo + hi * 2^256) % modulus c := (add_mul_two256_mod hc lo hi).symm
  have hm4_le : m / 2^256 ≤ c := by
    have h1 : hi * c ≤ (2^256 - 1) * c := Nat.mul_le_mul_right c (Nat.le_sub_one_of_lt hhi)
    have h2 : lo + hi * c < 2^256 + (2^256 - 1) * c := Nat.add_lt_add_of_lt_of_le hlo h1
    have h3 : 2^256 + (2^256 - 1) * c ≤ 2^256 * (c + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
      have hge : c ≤ 2^256 * c := Nat.le_mul_of_pos_left c (by decide)
      omega
    have hlt : m < 2^256 * (c + 1) := Nat.lt_of_lt_of_le h2 h3
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
  let m2 := m % 2^256 + m / 2^256 * c
  have hm2_mod : m2 % modulus c = m % modulus c := by
    have hdiv : m % 2^256 + m / 2^256 * 2^256 = m := by
      rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod m (2^256)
    rw [show m2 % modulus c = (m % 2^256 + m / 2^256 * c) % modulus c from rfl,
        ← add_mul_two256_mod hc (m % 2^256) (m / 2^256), hdiv]
  have hm4c_lt : m / 2^256 * c < 2^68 := by
    have h1 : m / 2^256 * c ≤ c * c := Nat.mul_le_mul_right c hm4_le
    have h2 : c * c < 2^34 * 2^34 := Nat.mul_lt_mul_of_lt_of_lt hc hc
    exact Nat.lt_of_le_of_lt h1 h2
  have hm2_lt2 : m2 < 2^256 + 2^68 :=
    Nat.add_lt_add (Nat.mod_lt m (by decide)) hm4c_lt
  have hc_le : m2 / 2^256 ≤ 1 := by
    have hlt : m2 < 2^256 * 2 := Nat.lt_of_lt_of_le hm2_lt2 (by decide)
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
  change (m2 % 2^256 + if m2 / 2^256 = 0 then 0 else c) % 2^256 % modulus c =
    (lo + hi * 2^256) % modulus c
  split
  · rename_i hc0
    rw [Nat.add_zero]
    have hm2_lt : m2 < 2^256 := by
      have hdiv := Nat.div_add_mod m2 (2^256)
      rw [hc0, Nat.mul_zero, Nat.zero_add] at hdiv
      rw [← hdiv]; exact Nat.mod_lt m2 (by decide)
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt hm2_lt, hm2_mod, hm_mod]
  · rename_i hc0
    have hc1 : m2 / 2^256 = 1 := Nat.le_antisymm hc_le (Nat.pos_of_ne_zero hc0)
    have hdiv : 2^256 + m2 % 2^256 = m2 := by
      have h := Nat.div_add_mod m2 (2^256)
      rw [hc1, Nat.mul_one] at h; exact h
    have hrem_lt : m2 % 2^256 < 2^68 := by
      rw [← hdiv] at hm2_lt2
      exact Nat.lt_of_add_lt_add_left hm2_lt2
    have hu_lt : m2 % 2^256 + c < 2^256 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add hrem_lt hc) (by decide)
    rw [Nat.mod_eq_of_lt hu_lt]
    have hdiv2 : m2 = m2 % 2^256 + 1 * 2^256 := by
      rw [Nat.one_mul, Nat.add_comm]; exact hdiv.symm
    rw [← hm_mod, ← hm2_mod, hdiv2, add_mul_two256_mod hc, Nat.one_mul, Nat.add_mod_right,
        Nat.mod_mod, Nat.one_mul]

def mulMod (c : Nat) (a b : Limbs4) : Limbs4 :=
  let prod := a.val * b.val
  reduce512 c (prod % 2^256) (prod / 2^256)

theorem mulMod_val {c : Nat} (hc : c < 2^34) (a b : Limbs4) :
    (mulMod c a b).val = (a.val * b.val) % modulus c := by
  unfold mulMod
  have hlo : a.val * b.val % 2^256 < 2^256 := Nat.mod_lt _ (by decide)
  have hhi : a.val * b.val / 2^256 < 2^256 := by
    have hprod : a.val * b.val < 2^256 * 2^256 := Nat.mul_lt_mul_of_lt_of_lt a.val_lt b.val_lt
    exact Nat.div_lt_of_lt_mul hprod
  rw [reduce512_val hc hlo hhi]
  have hdiv : a.val * b.val % 2^256 + a.val * b.val / 2^256 * 2^256 = a.val * b.val := by
    have h := Nat.div_add_mod (a.val * b.val) (2^256)
    rw [Nat.mul_comm] at h; omega
  rw [hdiv]

theorem mulMod_canonical {c : Nat} (hc : c < 2^34) (a b : Limbs4) :
    Canonical c (mulMod c a b) := norm_canonical hc _

def sqrMod (c : Nat) (a : Limbs4) : Limbs4 := mulMod c a a
theorem sqrMod_val {c : Nat} (hc : c < 2^34) (a : Limbs4) :
    (sqrMod c a).val = (a.val * a.val) % modulus c := mulMod_val hc a a
theorem sqrMod_canonical {c : Nat} (hc : c < 2^34) (a : Limbs4) :
    Canonical c (sqrMod c a) := mulMod_canonical hc a a

def sqrNMod (c : Nat) (a : Limbs4) : Nat → Limbs4
  | 0 => a
  | n + 1 => sqrNMod c (sqrMod c a) n

theorem sqrNMod_val {c : Nat} (hc : c < 2^34) (a : Limbs4) (n : Nat) :
    (sqrNMod c a n).val % modulus c = a.val ^ (2^n) % modulus c := by
  induction n generalizing a with
  | zero => simp [sqrNMod]
  | succ k ih =>
    simp only [sqrNMod]
    rw [ih (sqrMod c a), Nat.pow_mod, sqrMod_val hc, ← Nat.pow_two, Nat.mod_mod, ← Nat.pow_mod,
        ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm 2 (2^k)]

/-! ### Limb-level 3-stage fold and 4x4 schoolbook multiply bridge -/

def reduceStage1 (c : Nat) (lo hi : Limbs4) : Limbs4 × BitVec 64 :=
  mulAdd1x4 (BitVec.ofNat 64 c) hi lo

def reduceStage2 (c : Nat) (m : Limbs4) (m4 : BitVec 64) : Limbs4 × Nat :=
  let c64 := BitVec.ofNat 64 c
  add4 m ⟨mul64 m4 c64, umulh64 m4 c64, 0#64, 0#64⟩

def reduceStage3 (c : Nat) (m2 : Limbs4) (carry : Nat) : Limbs4 :=
  norm c (add4C m2 (if carry = 0 then 0#64 else BitVec.ofNat 64 c)).1

def reduce512Limbs (c : Nat) (lo hi : Limbs4) : Limbs4 :=
  let s1 := reduceStage1 c lo hi
  let s2 := reduceStage2 c s1.1 s1.2
  reduceStage3 c s2.1 s2.2

private theorem ofNat64_toNat_of_lt34 {c : Nat} (hc : c < 2^34) :
    (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide))

theorem reduceStage1_spec {c : Nat} (hc : c < 2^34) (lo hi : Limbs4) :
    (reduceStage1 c lo hi).1.val = (lo.val + hi.val * c) % 2^256 ∧
    (reduceStage1 c lo hi).2.toNat = (lo.val + hi.val * c) / 2^256 := by
  have hc64 := ofNat64_toNat_of_lt34 hc
  have h1 : (mulAdd1x4 (BitVec.ofNat 64 c) hi lo).1.val +
      (mulAdd1x4 (BitVec.ofNat 64 c) hi lo).2.toNat * 2^256 = lo.val + hi.val * c :=
    (mulAdd1x4_val (BitVec.ofNat 64 c) hi lo).trans
      (congrArg (lo.val + ·) ((congrArg (· * hi.val) hc64).trans (Nat.mul_comm c hi.val)))
  exact mod_div_of_split256 (mulAdd1x4 (BitVec.ofNat 64 c) hi lo).1.val_lt h1

theorem reduceStage2_spec {c : Nat} (hc : c < 2^34) (m : Limbs4) (m4 : BitVec 64) :
    (reduceStage2 c m m4).1.val = (m.val + m4.toNat * c) % 2^256 ∧
    (reduceStage2 c m m4).2 = (m.val + m4.toNat * c) / 2^256 := by
  unfold reduceStage2
  have hc64 := ofNat64_toNat_of_lt34 hc
  let c64 := BitVec.ofNat 64 c
  have hprod : (mul64 m4 c64).toNat + (umulh64 m4 c64).toNat * 2^64 = m4.toNat * c :=
    (mul64_split m4 c64).trans (congrArg (m4.toNat * ·) hc64)
  have h2 : (add4 m ⟨mul64 m4 c64, umulh64 m4 c64, 0#64, 0#64⟩).1.val +
      (add4 m ⟨mul64 m4 c64, umulh64 m4 c64, 0#64, 0#64⟩).2 * 2^256 = m.val + m4.toNat * c :=
    (add4_val m ⟨mul64 m4 c64, umulh64 m4 c64, 0#64, 0#64⟩).trans
      (congrArg (m.val + ·) ((two_limbs_val _ _).trans hprod))
  exact mod_div_of_split256 (add4 m ⟨mul64 m4 c64, umulh64 m4 c64, 0#64, 0#64⟩).1.val_lt h2

theorem reduceStage3_spec {c : Nat} (hc : c < 2^34) (m2 : Limbs4) (carry : Nat) :
    reduceStage3 c m2 carry = norm c (Limbs4.ofNat (m2.val + if carry = 0 then 0 else c)) := by
  unfold reduceStage3
  rw [add4C_eq_ofNat]
  have hval : (if carry = 0 then 0#64 else BitVec.ofNat 64 c).toNat =
      if carry = 0 then 0 else c := by
    split
    · rfl
    · exact ofNat64_toNat_of_lt34 hc
  rw [hval]

theorem reduce512Limbs_eq {c : Nat} (hc : c < 2^34) (lo hi : Limbs4) :
    reduce512Limbs c lo hi = reduce512 c lo.val hi.val := by
  have h1 := reduceStage1_spec hc lo hi
  have h2 := reduceStage2_spec hc (reduceStage1 c lo hi).1 (reduceStage1 c lo hi).2
  have h3 := reduceStage3_spec hc (reduceStage2 c (reduceStage1 c lo hi).1 (reduceStage1 c lo hi).2).1
    (reduceStage2 c (reduceStage1 c lo hi).1 (reduceStage1 c lo hi).2).2
  change reduceStage3 c (reduceStage2 c (reduceStage1 c lo hi).1 (reduceStage1 c lo hi).2).1
    (reduceStage2 c (reduceStage1 c lo hi).1 (reduceStage1 c lo hi).2).2 = reduce512 c lo.val hi.val
  rw [h3, h2.1, h2.2, h1.1, h1.2]
  unfold reduce512; rfl

theorem mulModLimbs_val {c : Nat} (hc : c < 2^34) (a b : Limbs4) :
    (reduce512Limbs c (mul4x4 a b).1 (mul4x4 a b).2).val = (a.val * b.val) % modulus c := by
  rw [reduce512Limbs_eq hc, reduce512_val hc (mul4x4 a b).1.val_lt (mul4x4 a b).2.val_lt, mul4x4_val]

theorem mulModLimbs_canonical {c : Nat} (hc : c < 2^34) (a b : Limbs4) :
    Canonical c (reduce512Limbs c (mul4x4 a b).1 (mul4x4 a b).2) := by
  rw [reduce512Limbs_eq hc]; exact norm_canonical hc _

/-! ### Big-endian 32-byte roundtrip mod `p` -/

def fromBytesMod (c : Nat) (b : Nat → BitVec 8) : Limbs4 := norm c (fromBytes4 b)
def toBytesMod (c : Nat) (a : Limbs4) (i : Nat) : BitVec 8 := toBytes4 (norm c a) i

theorem fromBytesMod_canonical {c : Nat} (hc : c < 2^34) (b : Nat → BitVec 8) :
    Canonical c (fromBytesMod c b) := norm_canonical hc _

theorem fromBytesMod_toBytesMod {c : Nat} (hc : c < 2^34) {a : Limbs4} (ha : Canonical c a) :
    fromBytesMod c (toBytesMod c a) = a := by
  have hnorm : norm c a = a := by
    apply Limbs4.eq_of_val_eq
    rw [norm_val hc, Nat.mod_eq_of_lt ha]
  unfold fromBytesMod toBytesMod
  rw [hnorm, fromBytes4_toBytes4, hnorm]

end CertiFFI.Math.PseudoMersenne256
end
