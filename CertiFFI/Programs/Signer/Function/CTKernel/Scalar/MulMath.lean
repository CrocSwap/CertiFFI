/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep

/-!
# Pure Limb-Level Arithmetic Model for `ct_sc_mul` (D2915 Phase 2)

Mirrors the 4 arithmetic phases of `ct_sc_mul` (`mulP1` 4×4 schoolbook product,
`mulP2` Pass 1 reduction, `mulP3` Pass 2 reduction, `mulP4` Pass 3 reduction +
carry fold) and proves that applying `csRes (csRes ...)` equals `scMul a b` for
all canonical `a b : Limbs4`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.MulMath

open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-! ## Atomic 64-bit arithmetic helpers -/

set_option exponentiation.threshold 512

def n64 (x : BitVec 64) : Nat := x.toNat
theorem n64_eq (x : BitVec 64) : n64 x = x.toNat := rfl

def n1 (c : BitVec 1) : Nat := c.toNat
theorem n1_eq (c : BitVec 1) : n1 c = c.toNat := rfl

def zBit (c : BitVec 1) : Nat := if c = 0#1 then 1 else 0
theorem zBit_eq (c : BitVec 1) : zBit c = (if c = 0#1 then 1 else 0) := rfl

private theorem p2m (a b x : Nat) : 2 ^ a * (2 ^ b * x) = 2 ^ (a + b) * x := by
  rw [← Nat.mul_assoc, ← Nat.pow_add]

def hi64 (x y : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64)

def cinc64 (x : BitVec 64) (c : BitVec 1) : BitVec 64 :=
  if c = 1#1 then x + 1#64 else x

def cset64 (c : BitVec 1) : BitVec 64 :=
  if c = 1#1 then 1#64 else 0#64

def ltBit (x y : BitVec 64) : BitVec 1 :=
  if y.toNat ≤ x.toNat then 1#1 else 0#1

def cinc64CC (x : BitVec 64) (c : BitVec 1) : BitVec 64 :=
  if c = 0#1 then x + 1#64 else x

def cset64CC (c : BitVec 1) : BitVec 64 :=
  if c = 0#1 then 1#64 else 0#64

def cselCC (x : BitVec 64) (c : BitVec 1) : BitVec 64 :=
  if c = 0#1 then x else 0#64

def adcSum64 (x y : BitVec 64) (c : BitVec 1) : BitVec 64 :=
  x + y + BitVec.setWidth 64 c

theorem mul64_nat (x y : BitVec 64) :
    (x * y).toNat + 2 ^ 64 * (hi64 x y).toNat = x.toNat * y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hlt : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := by
    have : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
    omega
  unfold hi64
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

theorem hi64_lt (x y : BitVec 64) : (hi64 x y).toNat + 1 < 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold hi64
  rw [BitVec.toNat_ofNat]
  have h1 : (2 ^ 64 - 1) * (2 ^ 64 - 1) / 2 ^ 64 = 2 ^ 64 - 2 := by decide
  have h2 : x.toNat * y.toNat / 2 ^ 64 ≤ 2 ^ 64 - 2 := by
    have := Nat.div_le_div_right (c := 2 ^ 64) hle; omega
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem hi64_le_right (x y : BitVec 64) : (hi64 x y).toNat ≤ y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have h1 : x.toNat * y.toNat < 2 ^ 64 * y.toNat ∨ y.toNat = 0 := by
    by_cases h : y.toNat = 0
    · exact Or.inr h
    · exact Or.inl (Nat.mul_lt_mul_of_pos_right hx (by omega))
  unfold hi64; rw [BitVec.toNat_ofNat]
  rcases h1 with h1 | h0
  · have : x.toNat * y.toNat / 2 ^ 64 < y.toNat := by
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm y.toNat]; exact h1)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [h0]

theorem add64_nat (x y : BitVec 64) :
    (x + y).toNat + 2 ^ 64 * (addCarry64 x y).toNat = x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  unfold addCarry64
  rw [BitVec.toNat_add]
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat <;> simp [h] <;> omega

theorem adc64_nat (x y : BitVec 64) (c : BitVec 1) :
    (adcSum64 x y c).toNat + 2 ^ 64 * (adcCarry64 x y c).toNat =
      x.toNat + y.toNat + (c).toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hc : c = 0#1 ∨ c = 1#1 := by
    rcases c with ⟨v, hv⟩; match v, hv with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl
  unfold adcSum64 adcCarry64
  rcases hc with rfl | rfl <;>
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.one_mod]
  · by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat <;> simp [h] <;> omega
  · by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + 1 <;> simp [h] <;> omega

theorem cinc64_nat (x : BitVec 64) (c : BitVec 1) (hx : x.toNat + 1 < 2 ^ 64) :
    (cinc64 x c).toNat = x.toNat + c.toNat := by
  unfold cinc64
  rcases c with ⟨v, hv⟩; match v, hv with
  | 0, _ => simp | 1, _ => simp [BitVec.toNat_add]; omega

theorem cset64_nat (c : BitVec 1) :
    (cset64 c).toNat = c.toNat := by
  unfold cset64
  rcases c with ⟨v, hv⟩; match v, hv with
  | 0, _ => simp | 1, _ => simp

theorem cset64CC_nat (c : BitVec 1) :
    (cset64CC c).toNat = (if c = 0#1 then 1 else 0) := by
  unfold cset64CC; by_cases h : c = 0#1 <;> simp [h]

theorem cinc64CC_nat (x : BitVec 64) (c : BitVec 1) (hx : x.toNat + 1 < 2 ^ 64) :
    (cinc64CC x c).toNat = x.toNat + (if c = 0#1 then 1 else 0) := by
  unfold cinc64CC
  by_cases h : c = 0#1 <;> simp [h, BitVec.toNat_add] <;> omega

theorem ltBit_eq_zero (x y : BitVec 64) :
    (if ltBit x y = 0#1 then 1 else 0) = (if x.toNat < y.toNat then 1 else 0) := by
  unfold ltBit
  by_cases h : y.toNat ≤ x.toNat
  · have h' : ¬ (x.toNat < y.toNat) := by omega
    simp [h, h']
  · have h' : x.toNat < y.toNat := by omega
    simp [h, h']

theorem add_wrap_nat (a d : BitVec 64) :
    (a + d).toNat + 2 ^ 64 * (if (a + d).toNat < a.toNat then 1 else 0) = a.toNat + d.toNat := by
  have ha := a.isLt; have hd := d.isLt
  rw [BitVec.toNat_add]
  by_cases h : 2 ^ 64 ≤ a.toNat + d.toNat
  · have hlt : (a.toNat + d.toNat) % 2 ^ 64 < a.toNat := by omega
    simp [hlt]; omega
  · have hge : ¬ ((a.toNat + d.toNat) % 2 ^ 64 < a.toNat) := by omega
    simp [hge]; omega

theorem add_wrap2_nat (a d : BitVec 64) (c : BitVec 1) (hd : d.toNat + 1 < 2 ^ 64) :
    (adcSum64 a d c).toNat + 2 ^ 64 * (if (adcSum64 a d c).toNat < a.toNat then 1 else 0) =
      a.toNat + d.toNat + (c).toNat := by
  have ha := a.isLt
  have hc : c = 0#1 ∨ c = 1#1 := by
    rcases c with ⟨v, hv⟩; match v, hv with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl
  unfold adcSum64
  rcases hc with rfl | rfl <;>
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.one_mod]
  · by_cases h : 2 ^ 64 ≤ a.toNat + d.toNat
    · have hlt : (a.toNat + d.toNat) % 2 ^ 64 < a.toNat := by omega
      simp [hlt]; omega
    · have hge : ¬ ((a.toNat + d.toNat) % 2 ^ 64 < a.toNat) := by omega
      simp [hge]; omega
  · by_cases h : 2 ^ 64 ≤ a.toNat + d.toNat + 1
    · have hlt : (a.toNat + d.toNat + 1) % 2 ^ 64 < a.toNat := by omega
      simp [hlt]; omega
    · have hge : ¬ ((a.toNat + d.toNat + 1) % 2 ^ 64 < a.toNat) := by omega
      simp [hge]; omega

/-! ## Phase 1: 4×4 schoolbook multiplication (`a * b` -> 8 limbs), factored by column -/

def p1Col1 (h00 l10 h10 l01 h01 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let s1a := h00 + l10
  let c1a := addCarry64 h00 l10
  let k1a := cinc64 h10 c1a
  let p1  := s1a + l01
  let c1b := addCarry64 s1a l01
  let k1b := cinc64 h01 c1b
  (p1, k1a, k1b)

theorem p1Col1_eq (h00 l10 h10 l01 h01 : BitVec 64)
    (hh10 : h10.toNat + 1 < 2 ^ 64) (hh01 : h01.toNat + 1 < 2 ^ 64) :
    let r := p1Col1 h00 l10 h10 l01 h01
    r.1.toNat + 2 ^ 64 * (r.2.1.toNat + r.2.2.toNat) =
      h00.toNat + l10.toNat + l01.toNat + 2 ^ 64 * (h10.toNat + h01.toNat) := by
  unfold p1Col1; dsimp only
  have ha1 := add64_nat h00 l10
  have hc1 := cinc64_nat h10 (addCarry64 h00 l10) hh10
  have ha2 := add64_nat (h00 + l10) l01
  have hc2 := cinc64_nat h01 (addCarry64 (h00 + l10) l01) hh01
  simp only [← n64_eq] at *; omega

def p1Col2 (k1a k1b l20 h20 l11 h11 l02 h02 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let s2a := k1a + k1b
  let c2a := addCarry64 k1a k1b
  let s2b := s2a + l20
  let c2b := addCarry64 s2a l20
  let k2a := cinc64 h20 c2b
  let k2b := adcSum64 k2a 0#64 c2a
  let c2c := cset64 (adcCarry64 k2a 0#64 c2a)
  let s2c := s2b + l11
  let c2d := addCarry64 s2b l11
  let k2d := cinc64 h11 c2d
  let k2e := k2b + k2d
  let c2e := cset64 (addCarry64 k2b k2d)
  let p2  := s2c + l02
  let c2f := addCarry64 s2c l02
  let k2f := cinc64 h02 c2f
  (p2, k2e, k2f, c2e, c2c)

theorem p1Col2_eq (k1a k1b l20 h20 l11 h11 l02 h02 : BitVec 64)
    (hh20 : h20.toNat + 1 < 2 ^ 64) (hh11 : h11.toNat + 1 < 2 ^ 64) (hh02 : h02.toNat + 1 < 2 ^ 64) :
    let r := p1Col2 k1a k1b l20 h20 l11 h11 l02 h02
    r.1.toNat + 2 ^ 64 * (r.2.1.toNat + r.2.2.1.toNat) + 2 ^ 128 * (r.2.2.2.1.toNat + r.2.2.2.2.toNat) =
      (k1a.toNat + k1b.toNat) + l20.toNat + l11.toNat + l02.toNat +
      2 ^ 64 * (h20.toNat + h11.toNat + h02.toNat) ∧
    r.2.2.2.1.toNat ≤ 1 ∧ r.2.2.2.2.toNat ≤ 1 := by
  unfold p1Col2; dsimp only
  have ha1 := add64_nat k1a k1b
  have ha2 := add64_nat (k1a + k1b) l20
  have hc1 := cinc64_nat h20 (addCarry64 (k1a + k1b) l20) hh20
  have ha3 := adc64_nat (cinc64 h20 (addCarry64 (k1a + k1b) l20)) 0#64 (addCarry64 k1a k1b)
  have hc2 := cset64_nat (adcCarry64 (cinc64 h20 (addCarry64 (k1a + k1b) l20)) 0#64 (addCarry64 k1a k1b))
  have ha4 := add64_nat (k1a + k1b + l20) l11
  have hc3 := cinc64_nat h11 (addCarry64 (k1a + k1b + l20) l11) hh11
  have ha5 := add64_nat (adcSum64 (cinc64 h20 (addCarry64 (k1a + k1b) l20)) 0#64 (addCarry64 k1a k1b))
    (cinc64 h11 (addCarry64 (k1a + k1b + l20) l11))
  have hc4 := cset64_nat (addCarry64 (adcSum64 (cinc64 h20 (addCarry64 (k1a + k1b) l20)) 0#64 (addCarry64 k1a k1b))
    (cinc64 h11 (addCarry64 (k1a + k1b + l20) l11)))
  have ha6 := add64_nat (k1a + k1b + l20 + l11) l02
  have hc5 := cinc64_nat h02 (addCarry64 (k1a + k1b + l20 + l11) l02) hh02
  have h0z : (0#64 : BitVec 64).toNat = 0 := rfl
  simp only [← n64_eq] at *; omega

def p1Col3 (k2e k2f c2e c2c l30 h30 l21 h21 l12 h12 l03 h03 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let s3a := k2e + k2f
  let cs3a := addCarry64 k2e k2f
  let c3a := adcSum64 c2e c2c cs3a
  let s3b := s3a + l30
  let cs3b := addCarry64 s3a l30
  let k3b := cinc64 h30 cs3b
  let k3c := c3a + k3b
  let ck3c := addCarry64 c3a k3b
  let s3c := s3b + l21
  let cs3c := addCarry64 s3b l21
  let k3d := cinc64 h21 cs3c
  let k3e := k3c + k3d
  let ck3e := addCarry64 k3c k3d
  let c3e := cset64 ck3e
  let c3f := cinc64 c3e ck3c
  let s3d := s3c + l12
  let cs3d := addCarry64 s3c l12
  let k3g := cinc64 h12 cs3d
  let k3h := k3e + k3g
  let c3h := cset64 (addCarry64 k3e k3g)
  let p3  := s3d + l03
  let cp3 := addCarry64 s3d l03
  let k3i := cinc64 h03 cp3
  (p3, k3h, k3i, c3f, c3h)

theorem p1Col3_eq (k2e k2f c2e c2c l30 h30 l21 h21 l12 h12 l03 h03 : BitVec 64)
    (hc2e : c2e.toNat ≤ 1) (hc2c : c2c.toNat ≤ 1)
    (hh30 : h30.toNat + 1 < 2 ^ 64) (hh21 : h21.toNat + 1 < 2 ^ 64)
    (hh12 : h12.toNat + 1 < 2 ^ 64) (hh03 : h03.toNat + 1 < 2 ^ 64) :
    let r := p1Col3 k2e k2f c2e c2c l30 h30 l21 h21 l12 h12 l03 h03
    r.1.toNat + 2 ^ 64 * (r.2.1.toNat + r.2.2.1.toNat) + 2 ^ 128 * (r.2.2.2.1.toNat + r.2.2.2.2.toNat) =
      (k2e.toNat + k2f.toNat) + 2 ^ 64 * (c2e.toNat + c2c.toNat) +
      l30.toNat + l21.toNat + l12.toNat + l03.toNat +
      2 ^ 64 * (h30.toNat + h21.toNat + h12.toNat + h03.toNat) ∧
    r.2.2.2.1.toNat ≤ 2 ∧ r.2.2.2.2.toNat ≤ 1 := by
  unfold p1Col3; dsimp only
  have ha1 := add64_nat k2e k2f
  have ha2 := adc64_nat c2e c2c (addCarry64 k2e k2f)
  have ha3 := add64_nat (k2e + k2f) l30
  have hc1 := cinc64_nat h30 (addCarry64 (k2e + k2f) l30) hh30
  have ha4 := add64_nat (adcSum64 c2e c2c (addCarry64 k2e k2f)) (cinc64 h30 (addCarry64 (k2e + k2f) l30))
  have ha5 := add64_nat (k2e + k2f + l30) l21
  have hc2 := cinc64_nat h21 (addCarry64 (k2e + k2f + l30) l21) hh21
  have ha6 := add64_nat (adcSum64 c2e c2c (addCarry64 k2e k2f) + cinc64 h30 (addCarry64 (k2e + k2f) l30))
    (cinc64 h21 (addCarry64 (k2e + k2f + l30) l21))
  have hc3 := cset64_nat (addCarry64 (adcSum64 c2e c2c (addCarry64 k2e k2f) + cinc64 h30 (addCarry64 (k2e + k2f) l30))
    (cinc64 h21 (addCarry64 (k2e + k2f + l30) l21)))
  have hc4 := cinc64_nat (cset64 (addCarry64 (adcSum64 c2e c2c (addCarry64 k2e k2f) + cinc64 h30 (addCarry64 (k2e + k2f) l30))
    (cinc64 h21 (addCarry64 (k2e + k2f + l30) l21))))
    (addCarry64 (adcSum64 c2e c2c (addCarry64 k2e k2f)) (cinc64 h30 (addCarry64 (k2e + k2f) l30))) (by omega)
  have ha7 := add64_nat (k2e + k2f + l30 + l21) l12
  have hc5 := cinc64_nat h12 (addCarry64 (k2e + k2f + l30 + l21) l12) hh12
  have ha8 := add64_nat (adcSum64 c2e c2c (addCarry64 k2e k2f) + cinc64 h30 (addCarry64 (k2e + k2f) l30) +
    cinc64 h21 (addCarry64 (k2e + k2f + l30) l21)) (cinc64 h12 (addCarry64 (k2e + k2f + l30 + l21) l12))
  have hc6 := cset64_nat (addCarry64 (adcSum64 c2e c2c (addCarry64 k2e k2f) + cinc64 h30 (addCarry64 (k2e + k2f) l30) +
    cinc64 h21 (addCarry64 (k2e + k2f + l30) l21)) (cinc64 h12 (addCarry64 (k2e + k2f + l30 + l21) l12)))
  have ha9 := add64_nat (k2e + k2f + l30 + l21 + l12) l03
  have hc7 := cinc64_nat h03 (addCarry64 (k2e + k2f + l30 + l21 + l12) l03) hh03
  simp only [← n64_eq] at *; omega

def p1Col4 (k3h k3i c3f c3h l31 h31 l22 h22 l13 h13 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let s4a := k3h + k3i
  let cs4a := addCarry64 k3h k3i
  let c4a := adcSum64 c3f c3h cs4a
  let s4b := s4a + l31
  let cs4b := addCarry64 s4a l31
  let k4b := cinc64 h31 cs4b
  let k4c := c4a + k4b
  let c4c := cset64 (addCarry64 c4a k4b)
  let s4c := s4b + l22
  let cs4c := addCarry64 s4b l22
  let k4d := cinc64 h22 cs4c
  let k4e := k4c + k4d
  let c4e := cset64 (addCarry64 k4c k4d)
  let p4  := s4c + l13
  let cp4 := addCarry64 s4c l13
  let k4f := cinc64 h13 cp4
  (p4, k4e, k4f, c4e, c4c)

theorem p1Col4_eq (k3h k3i c3f c3h l31 h31 l22 h22 l13 h13 : BitVec 64)
    (hc3f : c3f.toNat ≤ 2) (hc3h : c3h.toNat ≤ 1)
    (hh31 : h31.toNat + 1 < 2 ^ 64) (hh22 : h22.toNat + 1 < 2 ^ 64) (hh13 : h13.toNat + 1 < 2 ^ 64) :
    let r := p1Col4 k3h k3i c3f c3h l31 h31 l22 h22 l13 h13
    r.1.toNat + 2 ^ 64 * (r.2.1.toNat + r.2.2.1.toNat) + 2 ^ 128 * (r.2.2.2.1.toNat + r.2.2.2.2.toNat) =
      (k3h.toNat + k3i.toNat) + 2 ^ 64 * (c3f.toNat + c3h.toNat) +
      l31.toNat + l22.toNat + l13.toNat +
      2 ^ 64 * (h31.toNat + h22.toNat + h13.toNat) ∧
    r.2.2.2.1.toNat ≤ 1 ∧ r.2.2.2.2.toNat ≤ 1 := by
  unfold p1Col4; dsimp only
  have ha1 := add64_nat k3h k3i
  have ha2 := adc64_nat c3f c3h (addCarry64 k3h k3i)
  have ha3 := add64_nat (k3h + k3i) l31
  have hc1 := cinc64_nat h31 (addCarry64 (k3h + k3i) l31) hh31
  have ha4 := add64_nat (adcSum64 c3f c3h (addCarry64 k3h k3i)) (cinc64 h31 (addCarry64 (k3h + k3i) l31))
  have hc2 := cset64_nat (addCarry64 (adcSum64 c3f c3h (addCarry64 k3h k3i)) (cinc64 h31 (addCarry64 (k3h + k3i) l31)))
  have ha5 := add64_nat (k3h + k3i + l31) l22
  have hc3 := cinc64_nat h22 (addCarry64 (k3h + k3i + l31) l22) hh22
  have ha6 := add64_nat (adcSum64 c3f c3h (addCarry64 k3h k3i) + cinc64 h31 (addCarry64 (k3h + k3i) l31))
    (cinc64 h22 (addCarry64 (k3h + k3i + l31) l22))
  have hc4 := cset64_nat (addCarry64 (adcSum64 c3f c3h (addCarry64 k3h k3i) + cinc64 h31 (addCarry64 (k3h + k3i) l31))
    (cinc64 h22 (addCarry64 (k3h + k3i + l31) l22)))
  have ha7 := add64_nat (k3h + k3i + l31 + l22) l13
  have hc5 := cinc64_nat h13 (addCarry64 (k3h + k3i + l31 + l22) l13) hh13
  simp only [← n64_eq] at *; omega

def p1Col567 (k4e k4f c4e c4c l32 h32 l23 h23 l33 h33 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 :=
  let s5a := k4e + k4f
  let cs5a := addCarry64 k4e k4f
  let c5a := adcSum64 c4e c4c cs5a
  let s5b := s5a + l32
  let cs5b := addCarry64 s5a l32
  let k5b := cinc64 h32 cs5b
  let p5  := s5b + l23
  let cp5 := addCarry64 s5b l23
  let k5c := cinc64 h23 cp5
  let s6a := c5a + k5b
  let cs6a := addCarry64 c5a k5b
  let k6a := cinc64 h33 cs6a
  let s6b := s6a + k5c
  let cs6b := addCarry64 s6a k5c
  let c6b := cset64 cs6b
  let p6  := s6b + l33
  let cp6 := addCarry64 s6b l33
  let p7  := adcSum64 k6a c6b cp6
  (p5, p6, p7)

theorem p1Col567_eq (k4e k4f c4e c4c l32 h32 l23 h23 l33 h33 : BitVec 64)
    (hc4e : c4e.toNat ≤ 1) (hc4c : c4c.toNat ≤ 1)
    (hh32 : h32.toNat + 1 < 2 ^ 64) (hh23 : h23.toNat + 1 < 2 ^ 64) (hh33 : h33.toNat + 1 < 2 ^ 64) :
    let r := p1Col567 k4e k4f c4e c4c l32 h32 l23 h23 l33 h33
    ∃ topC : Nat,
      r.1.toNat + 2 ^ 64 * r.2.1.toNat + 2 ^ 128 * r.2.2.toNat + 2 ^ 192 * topC =
        (k4e.toNat + k4f.toNat) + 2 ^ 64 * (c4e.toNat + c4c.toNat) +
        l32.toNat + l23.toNat + 2 ^ 64 * (h32.toNat + h23.toNat + l33.toNat) +
        2 ^ 128 * h33.toNat := by
  unfold p1Col567; dsimp only
  have ha1 := add64_nat k4e k4f
  have ha2 := adc64_nat c4e c4c (addCarry64 k4e k4f)
  have ha3 := add64_nat (k4e + k4f) l32
  have hc1 := cinc64_nat h32 (addCarry64 (k4e + k4f) l32) hh32
  have ha4 := add64_nat (k4e + k4f + l32) l23
  have hc2 := cinc64_nat h23 (addCarry64 (k4e + k4f + l32) l23) hh23
  have ha5 := add64_nat (adcSum64 c4e c4c (addCarry64 k4e k4f)) (cinc64 h32 (addCarry64 (k4e + k4f) l32))
  have hc3 := cinc64_nat h33 (addCarry64 (adcSum64 c4e c4c (addCarry64 k4e k4f)) (cinc64 h32 (addCarry64 (k4e + k4f) l32))) hh33
  have ha6 := add64_nat (adcSum64 c4e c4c (addCarry64 k4e k4f) + cinc64 h32 (addCarry64 (k4e + k4f) l32))
    (cinc64 h23 (addCarry64 (k4e + k4f + l32) l23))
  have hc4 := cset64_nat (addCarry64 (adcSum64 c4e c4c (addCarry64 k4e k4f) + cinc64 h32 (addCarry64 (k4e + k4f) l32))
    (cinc64 h23 (addCarry64 (k4e + k4f + l32) l23)))
  have ha7 := add64_nat (adcSum64 c4e c4c (addCarry64 k4e k4f) + cinc64 h32 (addCarry64 (k4e + k4f) l32) +
    cinc64 h23 (addCarry64 (k4e + k4f + l32) l23)) l33
  have ha8 := adc64_nat (cinc64 h33 (addCarry64 (adcSum64 c4e c4c (addCarry64 k4e k4f)) (cinc64 h32 (addCarry64 (k4e + k4f) l32))))
    (cset64 (addCarry64 (adcSum64 c4e c4c (addCarry64 k4e k4f) + cinc64 h32 (addCarry64 (k4e + k4f) l32))
      (cinc64 h23 (addCarry64 (k4e + k4f + l32) l23))))
    (addCarry64 (adcSum64 c4e c4c (addCarry64 k4e k4f) + cinc64 h32 (addCarry64 (k4e + k4f) l32) +
      cinc64 h23 (addCarry64 (k4e + k4f + l32) l23)) l33)
  have hck := (addCarry64 k4e k4f).isLt
  refine ⟨(adcCarry64 (cinc64 h33 (addCarry64 (adcSum64 c4e c4c (addCarry64 k4e k4f)) (cinc64 h32 (addCarry64 (k4e + k4f) l32))))
    (cset64 (addCarry64 (adcSum64 c4e c4c (addCarry64 k4e k4f) + cinc64 h32 (addCarry64 (k4e + k4f) l32))
      (cinc64 h23 (addCarry64 (k4e + k4f + l32) l23))))
    (addCarry64 (adcSum64 c4e c4c (addCarry64 k4e k4f) + cinc64 h32 (addCarry64 (k4e + k4f) l32) +
      cinc64 h23 (addCarry64 (k4e + k4f + l32) l23)) l33)).toNat, ?_⟩
  simp only [← n64_eq] at *; omega

structure MulP1Out where
  p0 : BitVec 64
  p1 : BitVec 64
  p2 : BitVec 64
  p3 : BitVec 64
  p4 : BitVec 64
  p5 : BitVec 64
  p6 : BitVec 64
  p7 : BitVec 64

def mulP1 (a b : Limbs4) : MulP1Out :=
  let p0 := b.d0 * a.d0
  let c1 := p1Col1 (hi64 b.d0 a.d0) (b.d1 * a.d0) (hi64 b.d1 a.d0) (b.d0 * a.d1) (hi64 b.d0 a.d1)
  let c2 := p1Col2 c1.2.1 c1.2.2 (b.d2 * a.d0) (hi64 b.d2 a.d0) (b.d1 * a.d1) (hi64 b.d1 a.d1)
              (b.d0 * a.d2) (hi64 b.d0 a.d2)
  let c3 := p1Col3 c2.2.1 c2.2.2.1 c2.2.2.2.1 c2.2.2.2.2 (b.d3 * a.d0) (hi64 b.d3 a.d0)
              (b.d2 * a.d1) (hi64 b.d2 a.d1) (b.d1 * a.d2) (hi64 b.d1 a.d2) (b.d0 * a.d3) (hi64 b.d0 a.d3)
  let c4 := p1Col4 c3.2.1 c3.2.2.1 c3.2.2.2.1 c3.2.2.2.2 (b.d3 * a.d1) (hi64 b.d3 a.d1)
              (b.d2 * a.d2) (hi64 b.d2 a.d2) (b.d1 * a.d3) (hi64 b.d1 a.d3)
  let c5 := p1Col567 c4.2.1 c4.2.2.1 c4.2.2.2.1 c4.2.2.2.2 (b.d3 * a.d2) (hi64 b.d3 a.d2)
              (b.d2 * a.d3) (hi64 b.d2 a.d3) (b.d3 * a.d3) (hi64 b.d3 a.d3)
  ⟨p0, c1.1, c2.1, c3.1, c4.1, c5.1, c5.2.1, c5.2.2⟩

def MulP1Out.val (o : MulP1Out) : Nat :=
  o.p0.toNat + 2 ^ 64 * o.p1.toNat + 2 ^ 128 * o.p2.toNat + 2 ^ 192 * o.p3.toNat +
  2 ^ 256 * o.p4.toNat + 2 ^ 320 * o.p5.toNat + 2 ^ 384 * o.p6.toNat + 2 ^ 448 * o.p7.toNat

theorem mulP1_val (a b : Limbs4) : (mulP1 a b).val = a.val * b.val := by
  unfold mulP1 MulP1Out.val; dsimp only
  let c1 := p1Col1 (hi64 b.d0 a.d0) (b.d1 * a.d0) (hi64 b.d1 a.d0) (b.d0 * a.d1) (hi64 b.d0 a.d1)
  let c2 := p1Col2 c1.2.1 c1.2.2 (b.d2 * a.d0) (hi64 b.d2 a.d0) (b.d1 * a.d1) (hi64 b.d1 a.d1)
              (b.d0 * a.d2) (hi64 b.d0 a.d2)
  let c3 := p1Col3 c2.2.1 c2.2.2.1 c2.2.2.2.1 c2.2.2.2.2 (b.d3 * a.d0) (hi64 b.d3 a.d0)
              (b.d2 * a.d1) (hi64 b.d2 a.d1) (b.d1 * a.d2) (hi64 b.d1 a.d2) (b.d0 * a.d3) (hi64 b.d0 a.d3)
  let c4 := p1Col4 c3.2.1 c3.2.2.1 c3.2.2.2.1 c3.2.2.2.2 (b.d3 * a.d1) (hi64 b.d3 a.d1)
              (b.d2 * a.d2) (hi64 b.d2 a.d2) (b.d1 * a.d3) (hi64 b.d1 a.d3)
  have hc1 := p1Col1_eq (hi64 b.d0 a.d0) (b.d1 * a.d0) (hi64 b.d1 a.d0) (b.d0 * a.d1) (hi64 b.d0 a.d1)
    (hi64_lt b.d1 a.d0) (hi64_lt b.d0 a.d1)
  have hc2 := p1Col2_eq c1.2.1 c1.2.2
    (b.d2 * a.d0) (hi64 b.d2 a.d0) (b.d1 * a.d1) (hi64 b.d1 a.d1) (b.d0 * a.d2) (hi64 b.d0 a.d2)
    (hi64_lt b.d2 a.d0) (hi64_lt b.d1 a.d1) (hi64_lt b.d0 a.d2)
  have hc3 := p1Col3_eq c2.2.1 c2.2.2.1 c2.2.2.2.1 c2.2.2.2.2 (b.d3 * a.d0) (hi64 b.d3 a.d0)
    (b.d2 * a.d1) (hi64 b.d2 a.d1) (b.d1 * a.d2) (hi64 b.d1 a.d2) (b.d0 * a.d3) (hi64 b.d0 a.d3)
    hc2.2.1 hc2.2.2 (hi64_lt b.d3 a.d0) (hi64_lt b.d2 a.d1) (hi64_lt b.d1 a.d2) (hi64_lt b.d0 a.d3)
  have hc4 := p1Col4_eq c3.2.1 c3.2.2.1 c3.2.2.2.1 c3.2.2.2.2 (b.d3 * a.d1) (hi64 b.d3 a.d1)
    (b.d2 * a.d2) (hi64 b.d2 a.d2) (b.d1 * a.d3) (hi64 b.d1 a.d3)
    hc3.2.1 hc3.2.2 (hi64_lt b.d3 a.d1) (hi64_lt b.d2 a.d2) (hi64_lt b.d1 a.d3)
  obtain ⟨topC, hc5⟩ := p1Col567_eq c4.2.1 c4.2.2.1 c4.2.2.2.1 c4.2.2.2.2 (b.d3 * a.d2) (hi64 b.d3 a.d2)
    (b.d2 * a.d3) (hi64 b.d2 a.d3) (b.d3 * a.d3) (hi64 b.d3 a.d3)
    hc4.2.1 hc4.2.2 (hi64_lt b.d3 a.d2) (hi64_lt b.d2 a.d3) (hi64_lt b.d3 a.d3)
  have hm00 := mul64_nat b.d0 a.d0; have hm10 := mul64_nat b.d1 a.d0
  have hm01 := mul64_nat b.d0 a.d1; have hm20 := mul64_nat b.d2 a.d0
  have hm30 := mul64_nat b.d3 a.d0; have hm11 := mul64_nat b.d1 a.d1
  have hm02 := mul64_nat b.d0 a.d2; have hm03 := mul64_nat b.d0 a.d3
  have hm21 := mul64_nat b.d2 a.d1; have hm31 := mul64_nat b.d3 a.d1
  have hm12 := mul64_nat b.d1 a.d2; have hm22 := mul64_nat b.d2 a.d2
  have hm32 := mul64_nat b.d3 a.d2; have hm13 := mul64_nat b.d1 a.d3
  have hm23 := mul64_nat b.d2 a.d3; have hm33 := mul64_nat b.d3 a.d3
  have hexp : a.val * b.val =
      b.d0.toNat * a.d0.toNat +
      2 ^ 64 * (b.d1.toNat * a.d0.toNat + b.d0.toNat * a.d1.toNat) +
      2 ^ 128 * (b.d2.toNat * a.d0.toNat + b.d1.toNat * a.d1.toNat + b.d0.toNat * a.d2.toNat) +
      2 ^ 192 * (b.d3.toNat * a.d0.toNat + b.d2.toNat * a.d1.toNat + b.d1.toNat * a.d2.toNat + b.d0.toNat * a.d3.toNat) +
      2 ^ 256 * (b.d3.toNat * a.d1.toNat + b.d2.toNat * a.d2.toNat + b.d1.toNat * a.d3.toNat) +
      2 ^ 320 * (b.d3.toNat * a.d2.toNat + b.d2.toNat * a.d3.toNat) +
      2 ^ 384 * (b.d3.toNat * a.d3.toNat) := by
    have hmul : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : Nat),
        (x0 + 2 ^ 64 * x1 + 2 ^ 128 * x2 + 2 ^ 192 * x3) *
        (y0 + 2 ^ 64 * y1 + 2 ^ 128 * y2 + 2 ^ 192 * y3) =
        y0 * x0 +
        2 ^ 64 * (y1 * x0 + y0 * x1) +
        2 ^ 128 * (y2 * x0 + y1 * x1 + y0 * x2) +
        2 ^ 192 * (y3 * x0 + y2 * x1 + y1 * x2 + y0 * x3) +
        2 ^ 256 * (y3 * x1 + y2 * x2 + y1 * x3) +
        2 ^ 320 * (y3 * x2 + y2 * x3) +
        2 ^ 384 * (y3 * x3) := by
      intro x0 x1 x2 x3 y0 y1 y2 y3
      have h00 : x0 * y0 = y0 * x0 := Nat.mul_comm _ _
      have h01 : x0 * (2 ^ 64 * y1) = 2 ^ 64 * (y1 * x0) := by rw [Nat.mul_left_comm, Nat.mul_comm x0 y1]
      have h02 : x0 * (2 ^ 128 * y2) = 2 ^ 128 * (y2 * x0) := by rw [Nat.mul_left_comm, Nat.mul_comm x0 y2]
      have h03 : x0 * (2 ^ 192 * y3) = 2 ^ 192 * (y3 * x0) := by rw [Nat.mul_left_comm, Nat.mul_comm x0 y3]
      have h10 : 2 ^ 64 * x1 * y0 = 2 ^ 64 * (y0 * x1) := by rw [Nat.mul_assoc, Nat.mul_comm x1 y0]
      have h11 : 2 ^ 64 * x1 * (2 ^ 64 * y1) = 2 ^ 128 * (y1 * x1) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x1, ← Nat.mul_assoc, (show 2 ^ 64 * 2 ^ 64 = 2 ^ 128 from (Nat.pow_add 2 64 64).symm), Nat.mul_comm x1 y1]
      have h12 : 2 ^ 64 * x1 * (2 ^ 128 * y2) = 2 ^ 192 * (y2 * x1) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x1, ← Nat.mul_assoc, (show 2 ^ 64 * 2 ^ 128 = 2 ^ 192 from (Nat.pow_add 2 64 128).symm), Nat.mul_comm x1 y2]
      have h13 : 2 ^ 64 * x1 * (2 ^ 192 * y3) = 2 ^ 256 * (y3 * x1) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x1, ← Nat.mul_assoc, (show 2 ^ 64 * 2 ^ 192 = 2 ^ 256 from (Nat.pow_add 2 64 192).symm), Nat.mul_comm x1 y3]
      have h20 : 2 ^ 128 * x2 * y0 = 2 ^ 128 * (y0 * x2) := by rw [Nat.mul_assoc, Nat.mul_comm x2 y0]
      have h21 : 2 ^ 128 * x2 * (2 ^ 64 * y1) = 2 ^ 192 * (y1 * x2) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x2, ← Nat.mul_assoc, (show 2 ^ 128 * 2 ^ 64 = 2 ^ 192 from (Nat.pow_add 2 128 64).symm), Nat.mul_comm x2 y1]
      have h22 : 2 ^ 128 * x2 * (2 ^ 128 * y2) = 2 ^ 256 * (y2 * x2) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x2, ← Nat.mul_assoc, (show 2 ^ 128 * 2 ^ 128 = 2 ^ 256 from (Nat.pow_add 2 128 128).symm), Nat.mul_comm x2 y2]
      have h23 : 2 ^ 128 * x2 * (2 ^ 192 * y3) = 2 ^ 320 * (y3 * x2) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x2, ← Nat.mul_assoc, (show 2 ^ 128 * 2 ^ 192 = 2 ^ 320 from (Nat.pow_add 2 128 192).symm), Nat.mul_comm x2 y3]
      have h30 : 2 ^ 192 * x3 * y0 = 2 ^ 192 * (y0 * x3) := by rw [Nat.mul_assoc, Nat.mul_comm x3 y0]
      have h31 : 2 ^ 192 * x3 * (2 ^ 64 * y1) = 2 ^ 256 * (y1 * x3) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x3, ← Nat.mul_assoc, (show 2 ^ 192 * 2 ^ 64 = 2 ^ 256 from (Nat.pow_add 2 192 64).symm), Nat.mul_comm x3 y1]
      have h32 : 2 ^ 192 * x3 * (2 ^ 128 * y2) = 2 ^ 320 * (y2 * x3) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x3, ← Nat.mul_assoc, (show 2 ^ 192 * 2 ^ 128 = 2 ^ 320 from (Nat.pow_add 2 192 128).symm), Nat.mul_comm x3 y2]
      have h33 : 2 ^ 192 * x3 * (2 ^ 192 * y3) = 2 ^ 384 * (y3 * x3) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x3, ← Nat.mul_assoc, (show 2 ^ 192 * 2 ^ 192 = 2 ^ 384 from (Nat.pow_add 2 192 192).symm), Nat.mul_comm x3 y3]
      simp only [Nat.add_mul, Nat.mul_add, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
      omega
    have ha : a.val = a.d0.toNat + 2 ^ 64 * a.d1.toNat + 2 ^ 128 * a.d2.toNat + 2 ^ 192 * a.d3.toNat := by unfold Limbs4.val; omega
    have hb : b.val = b.d0.toNat + 2 ^ 64 * b.d1.toNat + 2 ^ 128 * b.d2.toNat + 2 ^ 192 * b.d3.toNat := by unfold Limbs4.val; omega
    rw [ha, hb]; exact hmul _ _ _ _ _ _ _ _
  have hab : a.val * b.val < 2 ^ 512 := by
    have := Nat.mul_lt_mul'' (Limbs4.val_lt a) (Limbs4.val_lt b); omega
  have h1 : c1.1.toNat + 2 ^ 64 * (c1.2.1.toNat + c1.2.2.toNat) =
      (hi64 b.d0 a.d0).toNat + (b.d1 * a.d0).toNat + (b.d0 * a.d1).toNat +
      2 ^ 64 * ((hi64 b.d1 a.d0).toNat + (hi64 b.d0 a.d1).toNat) := hc1
  have h2 : c2.1.toNat + 2 ^ 64 * (c2.2.1.toNat + c2.2.2.1.toNat) + 2 ^ 128 * (c2.2.2.2.1.toNat + c2.2.2.2.2.toNat) =
      (c1.2.1.toNat + c1.2.2.toNat) + (b.d2 * a.d0).toNat + (b.d1 * a.d1).toNat + (b.d0 * a.d2).toNat +
      2 ^ 64 * ((hi64 b.d2 a.d0).toNat + (hi64 b.d1 a.d1).toNat + (hi64 b.d0 a.d2).toNat) := hc2.1
  have h3 : c3.1.toNat + 2 ^ 64 * (c3.2.1.toNat + c3.2.2.1.toNat) + 2 ^ 128 * (c3.2.2.2.1.toNat + c3.2.2.2.2.toNat) =
      (c2.2.1.toNat + c2.2.2.1.toNat) + 2 ^ 64 * (c2.2.2.2.1.toNat + c2.2.2.2.2.toNat) +
      (b.d3 * a.d0).toNat + (b.d2 * a.d1).toNat + (b.d1 * a.d2).toNat + (b.d0 * a.d3).toNat +
      2 ^ 64 * ((hi64 b.d3 a.d0).toNat + (hi64 b.d2 a.d1).toNat + (hi64 b.d1 a.d2).toNat + (hi64 b.d0 a.d3).toNat) := hc3.1
  have h4 : c4.1.toNat + 2 ^ 64 * (c4.2.1.toNat + c4.2.2.1.toNat) + 2 ^ 128 * (c4.2.2.2.1.toNat + c4.2.2.2.2.toNat) =
      (c3.2.1.toNat + c3.2.2.1.toNat) + 2 ^ 64 * (c3.2.2.2.1.toNat + c3.2.2.2.2.toNat) +
      (b.d3 * a.d1).toNat + (b.d2 * a.d2).toNat + (b.d1 * a.d3).toNat +
      2 ^ 64 * ((hi64 b.d3 a.d1).toNat + (hi64 b.d2 a.d2).toNat + (hi64 b.d1 a.d3).toNat) := hc4.1
  -- Combine columns one at a time (each omega sees only 2-3 equations!)
  have hpow : ∀ k a b : Nat, k * (a + b) = k * a + k * b := Nat.mul_add
  have hcol01 : (b.d0 * a.d0).toNat + 2 ^ 64 * c1.1.toNat + 2 ^ 128 * (c1.2.1.toNat + c1.2.2.toNat) =
      b.d0.toNat * a.d0.toNat + 2 ^ 64 * ((b.d1 * a.d0).toNat + (b.d0 * a.d1).toNat) +
      2 ^ 128 * ((hi64 b.d1 a.d0).toNat + (hi64 b.d0 a.d1).toNat) := by
    have := congrArg (2 ^ 64 * ·) h1
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at this
    clear h1 hm10 hm01 hm20 hm30 hm11 hm02 hm03 hm21 hm31 hm12 hm22 hm32 hm13 hm23 hm33 hc1 hc2 hc3 hc4 hc5 h2 h3 h4 hexp hab
    simp only [← n64_eq] at hm00 this ⊢; omega
  have hcol02 : (b.d0 * a.d0).toNat + 2 ^ 64 * c1.1.toNat + 2 ^ 128 * c2.1.toNat +
      2 ^ 192 * (c2.2.1.toNat + c2.2.2.1.toNat) + 2 ^ 256 * (c2.2.2.2.1.toNat + c2.2.2.2.2.toNat) =
      b.d0.toNat * a.d0.toNat + 2 ^ 64 * (b.d1.toNat * a.d0.toNat + b.d0.toNat * a.d1.toNat) +
      2 ^ 128 * ((b.d2 * a.d0).toNat + (b.d1 * a.d1).toNat + (b.d0 * a.d2).toNat) +
      2 ^ 192 * ((hi64 b.d2 a.d0).toNat + (hi64 b.d1 a.d1).toNat + (hi64 b.d0 a.d2).toNat) := by
    have t2 := congrArg (2 ^ 128 * ·) h2
    have t10 := congrArg (2 ^ 64 * ·) hm10
    have t01 := congrArg (2 ^ 64 * ·) hm01
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t2 t10 t01
    clear h1 hm00 hm10 hm01 hm20 hm30 hm11 hm02 hm03 hm21 hm31 hm12 hm22 hm32 hm13 hm23 hm33 hc1 hc2 hc3 hc4 hc5 h2 h3 h4 hexp hab
    simp only [Nat.mul_add, ← n64_eq] at hcol01 t2 t10 t01 ⊢; omega
  have hcol03 : (b.d0 * a.d0).toNat + 2 ^ 64 * c1.1.toNat + 2 ^ 128 * c2.1.toNat + 2 ^ 192 * c3.1.toNat +
      2 ^ 256 * (c3.2.1.toNat + c3.2.2.1.toNat) + 2 ^ 320 * (c3.2.2.2.1.toNat + c3.2.2.2.2.toNat) =
      b.d0.toNat * a.d0.toNat + 2 ^ 64 * (b.d1.toNat * a.d0.toNat + b.d0.toNat * a.d1.toNat) +
      2 ^ 128 * (b.d2.toNat * a.d0.toNat + b.d1.toNat * a.d1.toNat + b.d0.toNat * a.d2.toNat) +
      2 ^ 192 * ((b.d3 * a.d0).toNat + (b.d2 * a.d1).toNat + (b.d1 * a.d2).toNat + (b.d0 * a.d3).toNat) +
      2 ^ 256 * ((hi64 b.d3 a.d0).toNat + (hi64 b.d2 a.d1).toNat + (hi64 b.d1 a.d2).toNat + (hi64 b.d0 a.d3).toNat) := by
    have t3 := congrArg (2 ^ 192 * ·) h3
    have t20 := congrArg (2 ^ 128 * ·) hm20
    have t11 := congrArg (2 ^ 128 * ·) hm11
    have t02 := congrArg (2 ^ 128 * ·) hm02
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t3 t20 t11 t02
    clear h1 hm00 hm10 hm01 hm20 hm30 hm11 hm02 hm03 hm21 hm31 hm12 hm22 hm32 hm13 hm23 hm33 hc1 hc2 hc3 hc4 hc5 h2 h3 h4 hexp hab hcol01
    simp only [Nat.mul_add, ← n64_eq] at hcol02 t3 t20 t11 t02 ⊢; omega
  have hcol04 : (b.d0 * a.d0).toNat + 2 ^ 64 * c1.1.toNat + 2 ^ 128 * c2.1.toNat + 2 ^ 192 * c3.1.toNat +
      2 ^ 256 * c4.1.toNat + 2 ^ 320 * (c4.2.1.toNat + c4.2.2.1.toNat) + 2 ^ 384 * (c4.2.2.2.1.toNat + c4.2.2.2.2.toNat) =
      b.d0.toNat * a.d0.toNat + 2 ^ 64 * (b.d1.toNat * a.d0.toNat + b.d0.toNat * a.d1.toNat) +
      2 ^ 128 * (b.d2.toNat * a.d0.toNat + b.d1.toNat * a.d1.toNat + b.d0.toNat * a.d2.toNat) +
      2 ^ 192 * (b.d3.toNat * a.d0.toNat + b.d2.toNat * a.d1.toNat + b.d1.toNat * a.d2.toNat + b.d0.toNat * a.d3.toNat) +
      2 ^ 256 * ((b.d3 * a.d1).toNat + (b.d2 * a.d2).toNat + (b.d1 * a.d3).toNat) +
      2 ^ 320 * ((hi64 b.d3 a.d1).toNat + (hi64 b.d2 a.d2).toNat + (hi64 b.d1 a.d3).toNat) := by
    have t4 := congrArg (2 ^ 256 * ·) h4
    have t30 := congrArg (2 ^ 192 * ·) hm30
    have t21 := congrArg (2 ^ 192 * ·) hm21
    have t12 := congrArg (2 ^ 192 * ·) hm12
    have t03 := congrArg (2 ^ 192 * ·) hm03
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t4 t30 t21 t12 t03
    clear h1 hm00 hm10 hm01 hm20 hm30 hm11 hm02 hm03 hm21 hm31 hm12 hm22 hm32 hm13 hm23 hm33 hc1 hc2 hc3 hc4 hc5 h2 h3 h4 hexp hab hcol01 hcol02
    simp only [Nat.mul_add, ← n64_eq] at hcol03 t4 t30 t21 t12 t03 ⊢; omega
  have hcol07 : (b.d0 * a.d0).toNat + 2 ^ 64 * c1.1.toNat + 2 ^ 128 * c2.1.toNat + 2 ^ 192 * c3.1.toNat +
      2 ^ 256 * c4.1.toNat + 2 ^ 320 * (p1Col567 c4.2.1 c4.2.2.1 c4.2.2.2.1 c4.2.2.2.2 (b.d3 * a.d2) (hi64 b.d3 a.d2)
        (b.d2 * a.d3) (hi64 b.d2 a.d3) (b.d3 * a.d3) (hi64 b.d3 a.d3)).1.toNat +
      2 ^ 384 * (p1Col567 c4.2.1 c4.2.2.1 c4.2.2.2.1 c4.2.2.2.2 (b.d3 * a.d2) (hi64 b.d3 a.d2)
        (b.d2 * a.d3) (hi64 b.d2 a.d3) (b.d3 * a.d3) (hi64 b.d3 a.d3)).2.1.toNat +
      2 ^ 448 * (p1Col567 c4.2.1 c4.2.2.1 c4.2.2.2.1 c4.2.2.2.2 (b.d3 * a.d2) (hi64 b.d3 a.d2)
        (b.d2 * a.d3) (hi64 b.d2 a.d3) (b.d3 * a.d3) (hi64 b.d3 a.d3)).2.2.toNat + 2 ^ 512 * topC = a.val * b.val := by
    have t5 := congrArg (2 ^ 320 * ·) hc5
    have t31 := congrArg (2 ^ 256 * ·) hm31
    have t22 := congrArg (2 ^ 256 * ·) hm22
    have t13 := congrArg (2 ^ 256 * ·) hm13
    have t32 := congrArg (2 ^ 320 * ·) hm32
    have t23 := congrArg (2 ^ 320 * ·) hm23
    have t33 := congrArg (2 ^ 384 * ·) hm33
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t5 t31 t22 t13 t32 t23 t33
    rw [hexp]
    clear h1 hm00 hm10 hm01 hm20 hm30 hm11 hm02 hm03 hm21 hm31 hm12 hm22 hm32 hm13 hm23 hm33 hc1 hc2 hc3 hc4 hc5 h2 h3 h4 hexp hab hcol01 hcol02 hcol03
    simp only [Nat.mul_add, ← n64_eq] at hcol04 t5 t31 t22 t13 t32 t23 t33 ⊢; omega
  have htop : topC = 0 := by
    clear h1 hm00 hm10 hm01 hm20 hm30 hm11 hm02 hm03 hm21 hm31 hm12 hm22 hm32 hm13 hm23 hm33 hc1 hc2 hc3 hc4 hc5 h2 h3 h4 hexp hcol01 hcol02 hcol03 hcol04
    simp only [← n64_eq] at hcol07 hab; omega
  rw [htop, Nat.mul_zero, Nat.add_zero] at hcol07
  exact hcol07

/-! ## Phase 2: Pass 1 reduction (`p4..p7 * scC + p0..p3` -> 6 limbs + wrap) -/

private theorem scC_sum_lt : scC0.toNat + scC1.toNat + 10 < 2 ^ 64 := by decide
private theorem hi64_scC0_lt1 (x : BitVec 64) : (hi64 x scC0).toNat + 1 < 2 ^ 64 := by
  have := hi64_le_right x scC0; have := scC_sum_lt; omega
private theorem hi64_scC1_lt2 (x : BitVec 64) : (hi64 x scC1).toNat + 2 < 2 ^ 64 := by
  have := hi64_le_right x scC1; have := scC_sum_lt; omega
private theorem hi64_scC1_lt4 (x : BitVec 64) : (hi64 x scC1).toNat + 4 < 2 ^ 64 := by
  have := hi64_le_right x scC1; have := scC_sum_lt; omega
private theorem hi64_scC10_lt3 (x y : BitVec 64) : (hi64 x scC1).toNat + (hi64 y scC0).toNat + 3 < 2 ^ 64 := by
  have := hi64_le_right x scC1; have := hi64_le_right y scC0; have := scC_sum_lt; omega
private theorem hi64_scC10_lt4 (x y : BitVec 64) : (hi64 x scC1).toNat + (hi64 y scC0).toNat + 4 < 2 ^ 64 := by
  have := hi64_le_right x scC1; have := hi64_le_right y scC0; have := scC_sum_lt; omega
private theorem scC_val : scC0.toNat + 2 ^ 64 * scC1.toNat + 2 ^ 128 = scC := by
  unfold scC scC0 scC1; decide
private theorem two256_eq : 2 ^ 256 = scN + scC := by unfold scC scN; decide

theorem cselCC_nat (x : BitVec 64) (c : BitVec 1) :
    (cselCC x c).toNat = (if c = 0#1 then 1 else 0) * x.toNat := by
  unfold cselCC; by_cases h : c = 0#1 <;> simp [h]

theorem add_wrap_delta (a d : BitVec 64) (x : BitVec 64) (h : x = a + d) :
    x.toNat + 2 ^ 64 * (if ltBit x a = 0#1 then 1 else 0) = a.toNat + d.toNat := by
  rw [h, ltBit_eq_zero]; exact add_wrap_nat a d

theorem add_wrap_adc (a d : BitVec 64) (c : BitVec 1) (hd : d.toNat + 1 < 2 ^ 64) :
    (adcSum64 a d c).toNat + 2 ^ 64 * (if ltBit (adcSum64 a d c) a = 0#1 then 1 else 0) =
      a.toNat + d.toNat + c.toNat := by
  rw [ltBit_eq_zero]
  have h := add_wrap2_nat a d c hd
  rcases c with ⟨v, hv⟩; match v, hv with
  | 0, _ => simpa using h | 1, _ => simpa using h

structure MulP2Out where
  q0 : BitVec 64
  q1 : BitVec 64
  q2 : BitVec 64
  q3 : BitVec 64
  q4 : BitVec 64
  q5 : BitVec 64
  p7 : BitVec 64

def mulP2 (p : MulP1Out) : MulP2Out :=
  -- Step 108..119: limb 0 & carry into limb 1
  let m4_0 := p.p4 * scC0                       -- x19 (step 94)
  let h4_0 := hi64 p.p4 scC0                    -- x7  (step 99)
  let m4_1 := p.p4 * scC1                       -- x20 (step 104)
  let q0   := m4_0 + p.p0                       -- x11 (step 108)
  let c108 := addCarry64 m4_0 p.p0
  let h4_1 := hi64 p.p4 scC1                    -- x2  (step 109)
  let s1a  := adcSum64 p.p1 h4_0 c108           -- x3  (step 111)
  let h5_0 := hi64 p.p5 scC0                    -- x4  (step 112)
  let s1b  := s1a + m4_1                        -- x5  (step 113)
  let c113 := addCarry64 s1a m4_1
  let m5_0 := p.p5 * scC0                       -- x6  (step 114)
  let k113 := cset64 c113                       -- x19 (step 115)
  let c116 := ltBit s1a p.p1                    -- step 116 (cmp x3, x10)
  let t2a  := p.p2 + h4_1                       -- x10 (step 117)
  let h5_1 := hi64 p.p5 scC1                    -- x18 (step 118)
  let t2b  := cinc64CC t2a c116                 -- x3  (step 119)
  -- Step 120..129: limb 1 & carry into limb 2
  let t2c  := t2b + h5_0                        -- x3  (step 120)
  let h6_0 := hi64 p.p6 scC0                    -- x7  (step 121)
  let q1   := s1b + m5_0                        -- x10 (step 122)
  let c122 := addCarry64 s1b m5_0
  let m5_1 := p.p5 * scC1                       -- x1  (step 123)
  let t2d  := adcSum64 t2c k113 c122            -- x3  (step 124)
  let c125 := ltBit t2d p.p2                    -- step 125 (cmp x3, x12)
  let t3a  := p.p3 + h5_1                       -- x12 (step 126)
  let m6_0 := p.p6 * scC0                       -- x2  (step 127)
  let k125 := cset64CC c125                     -- x5  (step 128)
  let s2a  := t2d + p.p4                        -- x15 (step 129)
  let c129 := addCarry64 t2d p.p4
  -- Step 130..143: limb 2 & carry into limb 3
  let t3b  := t3a + h6_0                        -- x12 (step 130)
  let h6_1 := hi64 p.p6 scC1                    -- x18 (step 132)
  let t3c  := adcSum64 t3b k125 c129            -- x3  (step 133)
  let s2b  := s2a + m5_1                        -- x12 (step 134)
  let c134 := addCarry64 s2a m5_1
  let h7_0 := hi64 p.p7 scC0                    -- x15 (step 135)
  let k134 := cset64 c134                       -- x1  (step 136)
  let q2   := s2b + m6_0                        -- x12 (step 137)
  let c137 := addCarry64 s2b m6_0
  let m6_1 := p.p6 * scC1                       -- x4  (step 138)
  let t3d  := adcSum64 t3c k134 c137            -- x1  (step 139)
  let c140 := ltBit t3d p.p3                    -- step 140 (cmp x1, x14)
  let t4a  := p.p6 + h6_1                       -- x18 (step 141)
  let m7_0 := p.p7 * scC0                       -- x2  (step 142)
  let k140 := cset64CC c140                     -- x14 (step 143)
  -- Step 144..159: limbs 3, 4, 5
  let s3a  := t3d + p.p5                        -- x16 (step 144)
  let c144 := addCarry64 t3d p.p5
  let t4b  := t4a + h7_0                        -- x15 (step 145)
  let m7_1 := p.p7 * scC1                       -- x18 (step 146)
  let t4c  := adcSum64 t4b k140 c144            -- x14 (step 147)
  let s3b  := s3a + m6_1                        -- x15 (step 148)
  let c148 := addCarry64 s3a m6_1
  let k148 := cset64 c148                       -- x16 (step 149)
  let q3   := s3b + m7_0                        -- x15 (step 150)
  let c150 := addCarry64 s3b m7_0
  let t4d  := adcSum64 t4c k148 c150            -- x14 (step 151)
  let h7_1 := hi64 p.p7 scC1                    -- x16 (step 152)
  let c153 := ltBit t4d p.p6                    -- step 153 (cmp x14, x17)
  let k153 := cset64CC c153                     -- x17 (step 154)
  let q4   := t4d + m7_1                        -- x14 (step 155)
  let c155 := addCarry64 t4d m7_1
  let t5a  := p.p7 + h7_1                       -- x16 (step 158)
  let q5   := adcSum64 t5a k153 c155            -- x16 (step 159)
  ⟨q0, q1, q2, q3, q4, q5, p.p7⟩

def MulP2Out.loVal (o : MulP2Out) : Nat :=
  o.q0.toNat + 2 ^ 64 * o.q1.toNat + 2 ^ 128 * o.q2.toNat + 2 ^ 192 * o.q3.toNat

def MulP2Out.hiVal (o : MulP2Out) : Nat :=
  o.q4.toNat + 2 ^ 64 * o.q5.toNat + 2 ^ 128 * (if ltBit o.q5 o.p7 = 0#1 then 1 else 0)

def MulP2Out.val (o : MulP2Out) : Nat := o.loVal + 2 ^ 256 * o.hiVal

private theorem bv_add_toNat_of_lt (x y : BitVec 64) (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem sw64_bit1_toNat (c : BitVec 1) : (BitVec.setWidth 64 c).toNat = c.toNat := by
  have := c.isLt; simp [BitVec.toNat_setWidth]; omega

private theorem cinc64CC_eq_add (x : BitVec 64) (c : BitVec 1) :
    cinc64CC x c = x + cset64CC c := by
  unfold cinc64CC cset64CC; by_cases h : c = 0#1 <;> simp [h, BitVec.add_zero]

private theorem wrap_sum3 (base a b : BitVec 64) (c1 c2 c3 : BitVec 1)
    (hbound : a.toNat + b.toNat + 3 < 2 ^ 64) :
    let t := adcSum64 (cinc64CC (base + a) c1 + b) (cset64 c2) c3
    t.toNat + 2 ^ 64 * (if ltBit t base = 0#1 then 1 else 0) =
      base.toNat + a.toNat + b.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat + c3.toNat := by
  dsimp only
  have hc1 := cset64CC_nat c1; have hc2 := cset64_nat c2; have hc3 := sw64_bit1_toNat c3
  have hb1 : (cset64CC c1).toNat ≤ 1 := by rw [hc1]; by_cases h : c1 = 0#1 <;> (simp [h]; try omega)
  have hb2 := c2.isLt; have hb3 := c3.isLt
  let d : BitVec 64 := a + cset64CC c1 + b + cset64 c2 + BitVec.setWidth 64 c3
  have heq : adcSum64 (cinc64CC (base + a) c1 + b) (cset64 c2) c3 = base + d := by
    unfold adcSum64 d; rw [cinc64CC_eq_add]; simp only [BitVec.add_assoc]
  have hd : d.toNat = a.toNat + b.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat + c3.toNat := by
    unfold d
    have h1 := bv_add_toNat_of_lt a (cset64CC c1) (by omega)
    have h2 := bv_add_toNat_of_lt (a + cset64CC c1) b (by omega)
    have h3 := bv_add_toNat_of_lt (a + cset64CC c1 + b) (cset64 c2) (by omega)
    have h4 := bv_add_toNat_of_lt (a + cset64CC c1 + b + cset64 c2) (BitVec.setWidth 64 c3) (by omega)
    omega
  rw [add_wrap_delta base d _ heq, hd]; omega

private theorem wrap_sum4 (base a b : BitVec 64) (c1 c2 c3 c4 : BitVec 1)
    (hbound : a.toNat + b.toNat + 4 < 2 ^ 64) :
    let t := adcSum64 (adcSum64 (base + a + b) (cset64CC c1) c2) (cset64 c3) c4
    t.toNat + 2 ^ 64 * (if ltBit t base = 0#1 then 1 else 0) =
      base.toNat + a.toNat + b.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat + c3.toNat + c4.toNat := by
  dsimp only
  have hc1 := cset64CC_nat c1; have hc2 := sw64_bit1_toNat c2
  have hc3 := cset64_nat c3; have hc4 := sw64_bit1_toNat c4
  have hb1 : (cset64CC c1).toNat ≤ 1 := by rw [hc1]; by_cases h : c1 = 0#1 <;> (simp [h]; try omega)
  have hb2 := c2.isLt; have hb3 := c3.isLt; have hb4 := c4.isLt
  let d : BitVec 64 := a + b + cset64CC c1 + BitVec.setWidth 64 c2 + cset64 c3 + BitVec.setWidth 64 c4
  have heq : adcSum64 (adcSum64 (base + a + b) (cset64CC c1) c2) (cset64 c3) c4 = base + d := by
    unfold adcSum64 d; simp only [BitVec.add_assoc]
  have hd : d.toNat = a.toNat + b.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat + c3.toNat + c4.toNat := by
    unfold d
    have h1 := bv_add_toNat_of_lt a b (by omega)
    have h2 := bv_add_toNat_of_lt (a + b) (cset64CC c1) (by omega)
    have h3 := bv_add_toNat_of_lt (a + b + cset64CC c1) (BitVec.setWidth 64 c2) (by omega)
    have h4 := bv_add_toNat_of_lt (a + b + cset64CC c1 + BitVec.setWidth 64 c2) (cset64 c3) (by omega)
    have h5 := bv_add_toNat_of_lt (a + b + cset64CC c1 + BitVec.setWidth 64 c2 + cset64 c3) (BitVec.setWidth 64 c4) (by omega)
    omega
  rw [add_wrap_delta base d _ heq, hd]; omega

private theorem wrap_sum2 (base a : BitVec 64) (c1 c2 : BitVec 1)
    (hbound : a.toNat + 2 < 2 ^ 64) :
    let t := adcSum64 (base + a) (cset64CC c1) c2
    t.toNat + 2 ^ 64 * (if ltBit t base = 0#1 then 1 else 0) =
      base.toNat + a.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat := by
  dsimp only
  have hc1 := cset64CC_nat c1; have hc2 := sw64_bit1_toNat c2
  have hb1 : (cset64CC c1).toNat ≤ 1 := by rw [hc1]; by_cases h : c1 = 0#1 <;> (simp [h]; try omega)
  have hb2 := c2.isLt
  let d : BitVec 64 := a + cset64CC c1 + BitVec.setWidth 64 c2
  have heq : adcSum64 (base + a) (cset64CC c1) c2 = base + d := by
    unfold adcSum64 d; simp only [BitVec.add_assoc]
  have hd : d.toNat = a.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat := by
    unfold d
    have h1 := bv_add_toNat_of_lt a (cset64CC c1) (by omega)
    have h2 := bv_add_toNat_of_lt (a + cset64CC c1) (BitVec.setWidth 64 c2) (by omega)
    omega
  rw [add_wrap_delta base d _ heq, hd]; omega

theorem mulP2_val (p : MulP1Out) :
    (mulP2 p).val =
      (p.p0.toNat + 2 ^ 64 * p.p1.toNat + 2 ^ 128 * p.p2.toNat + 2 ^ 192 * p.p3.toNat) +
      (p.p4.toNat + 2 ^ 64 * p.p5.toNat + 2 ^ 128 * p.p6.toNat + 2 ^ 192 * p.p7.toNat) * scC := by
  unfold mulP2 MulP2Out.val MulP2Out.loVal MulP2Out.hiVal
  dsimp only
  have hb := scC_sum_lt
  have h40 := hi64_le_right p.p4 scC0; have h41 := hi64_le_right p.p4 scC1
  have h50 := hi64_le_right p.p5 scC0; have h51 := hi64_le_right p.p5 scC1
  have h60 := hi64_le_right p.p6 scC0; have h61 := hi64_le_right p.p6 scC1
  have h70 := hi64_le_right p.p7 scC0; have h71 := hi64_le_right p.p7 scC1
  have hm40 := mul64_nat p.p4 scC0; have hm41 := mul64_nat p.p4 scC1
  have hm50 := mul64_nat p.p5 scC0; have hm51 := mul64_nat p.p5 scC1
  have hm60 := mul64_nat p.p6 scC0; have hm61 := mul64_nat p.p6 scC1
  have hm70 := mul64_nat p.p7 scC0; have hm71 := mul64_nat p.p7 scC1
  have ha108 := add64_nat (p.p4 * scC0) p.p0
  have hw116 := add_wrap_adc p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0) (hi64_scC0_lt1 p.p4)
  have ha113 := add64_nat (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0)) (p.p4 * scC1)
  have ha122 := add64_nat (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0) + p.p4 * scC1) (p.p5 * scC0)
  have hw125 := wrap_sum3 p.p2 (hi64 p.p4 scC1) (hi64 p.p5 scC0)
    (ltBit (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0)) p.p1)
    (addCarry64 (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0)) (p.p4 * scC1))
    (addCarry64 (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0) + p.p4 * scC1) (p.p5 * scC0))
    (hi64_scC10_lt3 p.p4 p.p5)
  let t2d := adcSum64 (cinc64CC (p.p2 + hi64 p.p4 scC1)
    (ltBit (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0)) p.p1) + hi64 p.p5 scC0)
    (cset64 (addCarry64 (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0)) (p.p4 * scC1)))
    (addCarry64 (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0) + p.p4 * scC1) (p.p5 * scC0))
  have ha129 := add64_nat t2d p.p4
  have ha134 := add64_nat (t2d + p.p4) (p.p5 * scC1)
  have ha137 := add64_nat (t2d + p.p4 + p.p5 * scC1) (p.p6 * scC0)
  have hw140 := wrap_sum4 p.p3 (hi64 p.p5 scC1) (hi64 p.p6 scC0)
    (ltBit t2d p.p2) (addCarry64 t2d p.p4) (addCarry64 (t2d + p.p4) (p.p5 * scC1))
    (addCarry64 (t2d + p.p4 + p.p5 * scC1) (p.p6 * scC0)) (hi64_scC10_lt4 p.p5 p.p6)
  let t3d := adcSum64 (adcSum64 (p.p3 + hi64 p.p5 scC1 + hi64 p.p6 scC0)
    (cset64CC (ltBit t2d p.p2)) (addCarry64 t2d p.p4))
    (cset64 (addCarry64 (t2d + p.p4) (p.p5 * scC1)))
    (addCarry64 (t2d + p.p4 + p.p5 * scC1) (p.p6 * scC0))
  have ha144 := add64_nat t3d p.p5
  have ha148 := add64_nat (t3d + p.p5) (p.p6 * scC1)
  have ha150 := add64_nat (t3d + p.p5 + p.p6 * scC1) (p.p7 * scC0)
  have hw153 := wrap_sum4 p.p6 (hi64 p.p6 scC1) (hi64 p.p7 scC0)
    (ltBit t3d p.p3) (addCarry64 t3d p.p5) (addCarry64 (t3d + p.p5) (p.p6 * scC1))
    (addCarry64 (t3d + p.p5 + p.p6 * scC1) (p.p7 * scC0)) (hi64_scC10_lt4 p.p6 p.p7)
  let t4d := adcSum64 (adcSum64 (p.p6 + hi64 p.p6 scC1 + hi64 p.p7 scC0)
    (cset64CC (ltBit t3d p.p3)) (addCarry64 t3d p.p5))
    (cset64 (addCarry64 (t3d + p.p5) (p.p6 * scC1)))
    (addCarry64 (t3d + p.p5 + p.p6 * scC1) (p.p7 * scC0))
  have ha155 := add64_nat t4d (p.p7 * scC1)
  have hw159 := wrap_sum2 p.p7 (hi64 p.p7 scC1) (ltBit t4d p.p6) (addCarry64 t4d (p.p7 * scC1)) (hi64_scC1_lt2 p.p7)
  rw [← scC_val]
  have hexp : ∀ (x4 x5 x6 x7 c0 c1 : Nat),
      (x4 + 2 ^ 64 * x5 + 2 ^ 128 * x6 + 2 ^ 192 * x7) * (c0 + 2 ^ 64 * c1 + 2 ^ 128) =
      x4 * c0 +
      2 ^ 64 * (x4 * c1 + x5 * c0) +
      2 ^ 128 * (x4 + x5 * c1 + x6 * c0) +
      2 ^ 192 * (x5 + x6 * c1 + x7 * c0) +
      2 ^ 256 * (x6 + x7 * c1) +
      2 ^ 320 * x7 := by
    intro x4 x5 x6 x7 c0 c1
    have h41 : x4 * (2 ^ 64 * c1) = 2 ^ 64 * (x4 * c1) := (Nat.mul_left_comm _ _ _).symm
    have h42 : x4 * 2 ^ 128 = 2 ^ 128 * x4 := Nat.mul_comm _ _
    have h50 : 2 ^ 64 * x5 * c0 = 2 ^ 64 * (x5 * c0) := Nat.mul_assoc _ _ _
    have h51 : 2 ^ 64 * x5 * (2 ^ 64 * c1) = 2 ^ 128 * (x5 * c1) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm x5, ← Nat.mul_assoc, (show 2 ^ 64 * 2 ^ 64 = 2 ^ 128 from (Nat.pow_add 2 64 64).symm)]
    have h52 : 2 ^ 64 * x5 * 2 ^ 128 = 2 ^ 192 * x5 := by
      rw [Nat.mul_right_comm, (show 2 ^ 64 * 2 ^ 128 = 2 ^ 192 from (Nat.pow_add 2 64 128).symm)]
    have h60 : 2 ^ 128 * x6 * c0 = 2 ^ 128 * (x6 * c0) := Nat.mul_assoc _ _ _
    have h61 : 2 ^ 128 * x6 * (2 ^ 64 * c1) = 2 ^ 192 * (x6 * c1) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm x6, ← Nat.mul_assoc, (show 2 ^ 128 * 2 ^ 64 = 2 ^ 192 from (Nat.pow_add 2 128 64).symm)]
    have h62 : 2 ^ 128 * x6 * 2 ^ 128 = 2 ^ 256 * x6 := by
      rw [Nat.mul_right_comm, (show 2 ^ 128 * 2 ^ 128 = 2 ^ 256 from (Nat.pow_add 2 128 128).symm)]
    have h70 : 2 ^ 192 * x7 * c0 = 2 ^ 192 * (x7 * c0) := Nat.mul_assoc _ _ _
    have h71 : 2 ^ 192 * x7 * (2 ^ 64 * c1) = 2 ^ 256 * (x7 * c1) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm x7, ← Nat.mul_assoc, (show 2 ^ 192 * 2 ^ 64 = 2 ^ 256 from (Nat.pow_add 2 192 64).symm)]
    have h72 : 2 ^ 192 * x7 * 2 ^ 128 = 2 ^ 320 * x7 := by
      rw [Nat.mul_right_comm, (show 2 ^ 192 * 2 ^ 128 = 2 ^ 320 from (Nat.pow_add 2 192 128).symm)]
    simp only [Nat.add_mul, Nat.mul_add, h41, h42, h50, h51, h52, h60, h61, h62, h70, h71, h72]
    ac_rfl
  rw [hexp]
  -- Eliminate all 5 `if ltBit ... = 0#1 then 1 else 0` by naming them as Nat
  let w1 := zBit (ltBit (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0)) p.p1)
  let w2 := zBit (ltBit t2d p.p2)
  let w3 := zBit (ltBit t3d p.p3)
  let w4 := zBit (ltBit t4d p.p6)
  let w5 := zBit (ltBit (adcSum64 (p.p7 + hi64 p.p7 scC1) (cset64CC (ltBit t4d p.p6)) (addCarry64 t4d (p.p7 * scC1))) p.p7)
  have hc0 : (p.p4 * scC0 + p.p0).toNat + 2 ^ 64 * (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0)).toNat + 2 ^ 128 * w1 =
      p.p0.toNat + 2 ^ 64 * p.p1.toNat + p.p4.toNat * scC0.toNat := by
    have t1 := congrArg (2 ^ 64 * ·) hw116
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t1
    clear hb h40 h41 h50 h51 h60 h61 h70 h71 hm41 hm50 hm51 hm60 hm61 hm70 hm71 ha113 ha122 hw125 ha129 ha134 ha137 hw140 ha144 ha148 ha150 hw153 ha155 hw159 hexp hw116
    dsimp only [w1] at ⊢; simp only [← n64_eq, ← zBit_eq] at ha108 hm40 t1 ⊢; omega
  have hc1 : (p.p4 * scC0 + p.p0).toNat + 2 ^ 64 * (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0) + p.p4 * scC1 + p.p5 * scC0).toNat +
      2 ^ 128 * t2d.toNat + 2 ^ 192 * w2 =
      p.p0.toNat + 2 ^ 64 * p.p1.toNat + 2 ^ 128 * p.p2.toNat +
      p.p4.toNat * scC0.toNat + 2 ^ 64 * (p.p4.toNat * scC1.toNat + p.p5.toNat * scC0.toNat) := by
    have t1 := congrArg (2 ^ 64 * ·) ha113
    have t2 := congrArg (2 ^ 64 * ·) ha122
    have t3 := congrArg (2 ^ 128 * ·) hw125
    have t4 := congrArg (2 ^ 64 * ·) hm41
    have t5 := congrArg (2 ^ 64 * ·) hm50
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t1 t2 t3 t4 t5
    clear hb h40 h41 h50 h51 h60 h61 h70 h71 hm40 hm41 hm50 hm51 hm60 hm61 hm70 hm71 ha108 hw116 ha113 ha122 hw125 ha129 ha134 ha137 hw140 ha144 ha148 ha150 hw153 ha155 hw159 hexp
    dsimp only [t2d, w1, w2] at hc0 t1 t2 t3 t4 t5 ⊢; simp only [Nat.mul_add, ← n64_eq, ← zBit_eq] at hc0 t1 t2 t3 t4 t5 ⊢; omega
  have hc2 : (p.p4 * scC0 + p.p0).toNat + 2 ^ 64 * (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0) + p.p4 * scC1 + p.p5 * scC0).toNat +
      2 ^ 128 * (t2d + p.p4 + p.p5 * scC1 + p.p6 * scC0).toNat + 2 ^ 192 * t3d.toNat + 2 ^ 256 * w3 =
      p.p0.toNat + 2 ^ 64 * p.p1.toNat + 2 ^ 128 * p.p2.toNat + 2 ^ 192 * p.p3.toNat +
      p.p4.toNat * scC0.toNat + 2 ^ 64 * (p.p4.toNat * scC1.toNat + p.p5.toNat * scC0.toNat) +
      2 ^ 128 * (p.p4.toNat + p.p5.toNat * scC1.toNat + p.p6.toNat * scC0.toNat) := by
    have t1 := congrArg (2 ^ 128 * ·) ha129
    have t2 := congrArg (2 ^ 128 * ·) ha134
    have t3 := congrArg (2 ^ 128 * ·) ha137
    have t4 := congrArg (2 ^ 192 * ·) hw140
    have t5 := congrArg (2 ^ 128 * ·) hm51
    have t6 := congrArg (2 ^ 128 * ·) hm60
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t1 t2 t3 t4 t5 t6
    clear hb h40 h41 h50 h51 h60 h61 h70 h71 hm40 hm41 hm50 hm51 hm60 hm61 hm70 hm71 ha108 hw116 ha113 ha122 hw125 ha129 ha134 ha137 hw140 ha144 ha148 ha150 hw153 ha155 hw159 hexp hc0
    dsimp only [t2d, t3d, w2, w3] at hc1 t1 t2 t3 t4 t5 t6 ⊢; simp only [Nat.mul_add, ← n64_eq, ← zBit_eq] at hc1 t1 t2 t3 t4 t5 t6 ⊢; omega
  have hc3 : (p.p4 * scC0 + p.p0).toNat + 2 ^ 64 * (adcSum64 p.p1 (hi64 p.p4 scC0) (addCarry64 (p.p4 * scC0) p.p0) + p.p4 * scC1 + p.p5 * scC0).toNat +
      2 ^ 128 * (t2d + p.p4 + p.p5 * scC1 + p.p6 * scC0).toNat + 2 ^ 192 * (t3d + p.p5 + p.p6 * scC1 + p.p7 * scC0).toNat +
      2 ^ 256 * t4d.toNat + 2 ^ 320 * w4 =
      p.p0.toNat + 2 ^ 64 * p.p1.toNat + 2 ^ 128 * p.p2.toNat + 2 ^ 192 * p.p3.toNat +
      p.p4.toNat * scC0.toNat + 2 ^ 64 * (p.p4.toNat * scC1.toNat + p.p5.toNat * scC0.toNat) +
      2 ^ 128 * (p.p4.toNat + p.p5.toNat * scC1.toNat + p.p6.toNat * scC0.toNat) +
      2 ^ 192 * (p.p5.toNat + p.p6.toNat * scC1.toNat + p.p7.toNat * scC0.toNat) + 2 ^ 256 * p.p6.toNat := by
    have t1 := congrArg (2 ^ 192 * ·) ha144
    have t2 := congrArg (2 ^ 192 * ·) ha148
    have t3 := congrArg (2 ^ 192 * ·) ha150
    have t4 := congrArg (2 ^ 256 * ·) hw153
    have t5 := congrArg (2 ^ 192 * ·) hm61
    have t6 := congrArg (2 ^ 192 * ·) hm70
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t1 t2 t3 t4 t5 t6
    clear hb h40 h41 h50 h51 h60 h61 h70 h71 hm40 hm41 hm50 hm51 hm60 hm61 hm70 hm71 ha108 hw116 ha113 ha122 hw125 ha129 ha134 ha137 hw140 ha144 ha148 ha150 hw153 ha155 hw159 hexp hc0 hc1
    dsimp only [t2d, t3d, t4d, w3, w4] at hc2 t1 t2 t3 t4 t5 t6 ⊢; simp only [Nat.mul_add, ← n64_eq, ← zBit_eq] at hc2 t1 t2 t3 t4 t5 t6 ⊢; omega
  have t1 := congrArg (2 ^ 256 * ·) ha155
  have t2 := congrArg (2 ^ 320 * ·) hw159
  have t3 := congrArg (2 ^ 256 * ·) hm71
  simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t1 t2 t3 ⊢
  clear hb h40 h41 h50 h51 h60 h61 h70 h71 hm40 hm41 hm50 hm51 hm60 hm61 hm70 hm71 ha108 hw116 ha113 ha122 hw125 ha129 ha134 ha137 hw140 ha144 ha148 ha150 hw153 ha155 hw159 hexp hc0 hc1 hc2
  dsimp only [t2d, t3d, t4d, w4, w5] at hc3 t1 t2 t3 ⊢; simp only [Nat.mul_add, ← n64_eq, ← zBit_eq] at hc3 t1 t2 t3 ⊢; omega

/-! ## Phase 3: Pass 2 reduction (`q4..q5 + wrap` -> 5 limbs) -/

structure MulP3Out where
  r0 : BitVec 64
  r1 : BitVec 64
  r2 : BitVec 64
  r3 : BitVec 64
  r4 : BitVec 64

def mulP3 (q : MulP2Out) : MulP3Out :=
  let m4_0 := q.q4 * scC0                       -- x1  (step 156)
  let h4_0 := hi64 q.q4 scC0                    -- x18 (step 157)
  let m4_1 := q.q4 * scC1                       -- x2  (step 160)
  let r0   := q.q0 + m4_0                       -- x11 (step 161)
  let c161 := addCarry64 q.q0 m4_0
  let h4_1 := hi64 q.q4 scC1                    -- x3  (step 162)
  let s1a  := adcSum64 q.q1 h4_0 c161           -- x18 (step 163)
  let h5_0 := hi64 q.q5 scC0                    -- x17 (step 164)
  let s1b  := s1a + m4_1                        -- x2  (step 165)
  let c165 := addCarry64 s1a m4_1
  let m5_0 := q.q5 * scC0                       -- x1  (step 166)
  let k165 := cset64 c165                       -- x5  (step 167)
  let c168 := ltBit s1a q.q1                    -- step 168 (cmp x18, x10)
  let t2a  := q.q2 + h4_1                       -- x3  (step 169)
  let h5_1 := hi64 q.q5 scC1                    -- x4  (step 170)
  let t2b  := t2a + h5_0                        -- x10 (step 171)
  let m5_1 := q.q5 * scC1                       -- x17 (step 172)
  let t2c  := cinc64CC t2b c168                 -- x10 (step 173)
  let r1   := s1b + m5_0                        -- x18 (step 174)
  let c174 := addCarry64 s1b m5_0
  let t2d  := adcSum64 t2c k165 c174            -- x10 (step 175)
  let c176 := ltBit t2d q.q2                    -- step 176 (cmp x10, x12)
  let k176 := cset64CC c176                     -- x12 (step 177)
  let s2a  := t2d + q.q4                        -- x10 (step 178)
  let c178 := addCarry64 t2d q.q4
  let t3a  := q.q3 + h5_1                       -- x14 (step 179)
  let t3b  := adcSum64 t3a k176 c178            -- x12 (step 180)
  let s2b  := s2a + m5_1                        -- x10 (step 181)
  let c181 := addCarry64 s2a m5_1
  let k181 := cset64 c181                       -- x14 (step 182)
  let cw   := ltBit q.q5 q.p7                   -- step 183 / 189 (cmp x16, x13)
  let w0   := cselCC scC0 cw                    -- x17 (step 184)
  let r2   := s2b + w0                          -- x10 (step 185)
  let c185 := addCarry64 s2b w0
  let t3c  := adcSum64 t3b k181 c185            -- x12 (step 186)
  let c187 := ltBit t3c q.q3                    -- step 187 (cmp x12, x15)
  let k187 := cset64CC c187                     -- x14 (step 188)
  let w1   := cselCC scC1 cw                    -- x13 (step 190)
  let k191 := cinc64CC k187 cw                  -- x14 (step 191)
  let s3a  := t3c + q.q5                        -- x12 (step 192)
  let c192 := addCarry64 t3c q.q5
  let k192 := cset64 c192                       -- x15 (step 193)
  let r3   := s3a + w1                          -- x12 (step 194)
  let c194 := addCarry64 s3a w1
  let r4   := adcSum64 k191 k192 c194           -- x13 (step 195)
  ⟨r0, r1, r2, r3, r4⟩

def MulP3Out.loVal (o : MulP3Out) : Nat :=
  o.r0.toNat + 2 ^ 64 * o.r1.toNat + 2 ^ 128 * o.r2.toNat + 2 ^ 192 * o.r3.toNat

def MulP3Out.val (o : MulP3Out) : Nat := o.loVal + 2 ^ 256 * o.r4.toNat

private theorem wrap_sum3b (base a b : BitVec 64) (c1 c2 c3 : BitVec 1)
    (hbound : a.toNat + b.toNat + 3 < 2 ^ 64) :
    let t := adcSum64 (cinc64CC (base + a + b) c1) (cset64 c2) c3
    t.toNat + 2 ^ 64 * (if ltBit t base = 0#1 then 1 else 0) =
      base.toNat + a.toNat + b.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat + c3.toNat := by
  dsimp only
  have hc1 := cset64CC_nat c1; have hc2 := cset64_nat c2; have hc3 := sw64_bit1_toNat c3
  have hb1 : (cset64CC c1).toNat ≤ 1 := by rw [hc1]; by_cases h : c1 = 0#1 <;> (simp [h]; try omega)
  have hb2 := c2.isLt; have hb3 := c3.isLt
  let d : BitVec 64 := a + b + cset64CC c1 + cset64 c2 + BitVec.setWidth 64 c3
  have heq : adcSum64 (cinc64CC (base + a + b) c1) (cset64 c2) c3 = base + d := by
    unfold adcSum64 d; rw [cinc64CC_eq_add]; simp only [BitVec.add_assoc]
  have hd : d.toNat = a.toNat + b.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat + c3.toNat := by
    unfold d
    have h1 := bv_add_toNat_of_lt a b (by omega)
    have h2 := bv_add_toNat_of_lt (a + b) (cset64CC c1) (by omega)
    have h3 := bv_add_toNat_of_lt (a + b + cset64CC c1) (cset64 c2) (by omega)
    have h4 := bv_add_toNat_of_lt (a + b + cset64CC c1 + cset64 c2) (BitVec.setWidth 64 c3) (by omega)
    omega
  rw [add_wrap_delta base d _ heq, hd]; omega

private theorem wrap_sum3c (base a : BitVec 64) (c1 c2 c3 c4 : BitVec 1)
    (hbound : a.toNat + 4 < 2 ^ 64) :
    let t := adcSum64 (adcSum64 (base + a) (cset64CC c1) c2) (cset64 c3) c4
    t.toNat + 2 ^ 64 * (if ltBit t base = 0#1 then 1 else 0) =
      base.toNat + a.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat + c3.toNat + c4.toNat := by
  dsimp only
  have hc1 := cset64CC_nat c1; have hc2 := sw64_bit1_toNat c2
  have hc3 := cset64_nat c3; have hc4 := sw64_bit1_toNat c4
  have hb1 : (cset64CC c1).toNat ≤ 1 := by rw [hc1]; by_cases h : c1 = 0#1 <;> (simp [h]; try omega)
  have hb2 := c2.isLt; have hb3 := c3.isLt; have hb4 := c4.isLt
  let d : BitVec 64 := a + cset64CC c1 + BitVec.setWidth 64 c2 + cset64 c3 + BitVec.setWidth 64 c4
  have heq : adcSum64 (adcSum64 (base + a) (cset64CC c1) c2) (cset64 c3) c4 = base + d := by
    unfold adcSum64 d; simp only [BitVec.add_assoc]
  have hd : d.toNat = a.toNat + (if c1 = 0#1 then 1 else 0) + c2.toNat + c3.toNat + c4.toNat := by
    unfold d
    have h1 := bv_add_toNat_of_lt a (cset64CC c1) (by omega)
    have h2 := bv_add_toNat_of_lt (a + cset64CC c1) (BitVec.setWidth 64 c2) (by omega)
    have h3 := bv_add_toNat_of_lt (a + cset64CC c1 + BitVec.setWidth 64 c2) (cset64 c3) (by omega)
    have h4 := bv_add_toNat_of_lt (a + cset64CC c1 + BitVec.setWidth 64 c2 + cset64 c3) (BitVec.setWidth 64 c4) (by omega)
    omega
  rw [add_wrap_delta base d _ heq, hd]; omega

theorem mulP3_val (q : MulP2Out) :
    (mulP3 q).val = q.loVal + q.hiVal * scC ∧ (mulP3 q).r4.toNat ≤ 4 := by
  unfold mulP3 MulP3Out.val MulP3Out.loVal MulP2Out.loVal MulP2Out.hiVal
  dsimp only
  have hb := scC_sum_lt
  have h40 := hi64_le_right q.q4 scC0; have h41 := hi64_le_right q.q4 scC1
  have h50 := hi64_le_right q.q5 scC0; have h51 := hi64_le_right q.q5 scC1
  have hm40 := mul64_nat q.q4 scC0; have hm41 := mul64_nat q.q4 scC1
  have hm50 := mul64_nat q.q5 scC0; have hm51 := mul64_nat q.q5 scC1
  have ha161 := add64_nat q.q0 (q.q4 * scC0)
  have hw168 := add_wrap_adc q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0)) (hi64_scC0_lt1 q.q4)
  have ha165 := add64_nat (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0))) (q.q4 * scC1)
  have ha174 := add64_nat (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0)) + q.q4 * scC1) (q.q5 * scC0)
  have hw176 := wrap_sum3b q.q2 (hi64 q.q4 scC1) (hi64 q.q5 scC0)
    (ltBit (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0))) q.q1)
    (addCarry64 (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0))) (q.q4 * scC1))
    (addCarry64 (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0)) + q.q4 * scC1) (q.q5 * scC0))
    (hi64_scC10_lt3 q.q4 q.q5)
  let t2d := adcSum64 (cinc64CC (q.q2 + hi64 q.q4 scC1 + hi64 q.q5 scC0)
    (ltBit (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0))) q.q1))
    (cset64 (addCarry64 (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0))) (q.q4 * scC1)))
    (addCarry64 (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0)) + q.q4 * scC1) (q.q5 * scC0))
  have ha178 := add64_nat t2d q.q4
  have ha181 := add64_nat (t2d + q.q4) (q.q5 * scC1)
  have hw0 := cselCC_nat scC0 (ltBit q.q5 q.p7)
  have ha185 := add64_nat (t2d + q.q4 + q.q5 * scC1) (cselCC scC0 (ltBit q.q5 q.p7))
  have hw187 := wrap_sum3c q.q3 (hi64 q.q5 scC1)
    (ltBit t2d q.q2) (addCarry64 t2d q.q4) (addCarry64 (t2d + q.q4) (q.q5 * scC1))
    (addCarry64 (t2d + q.q4 + q.q5 * scC1) (cselCC scC0 (ltBit q.q5 q.p7))) (hi64_scC1_lt4 q.q5)
  let t3c := adcSum64 (adcSum64 (q.q3 + hi64 q.q5 scC1) (cset64CC (ltBit t2d q.q2)) (addCarry64 t2d q.q4))
    (cset64 (addCarry64 (t2d + q.q4) (q.q5 * scC1)))
    (addCarry64 (t2d + q.q4 + q.q5 * scC1) (cselCC scC0 (ltBit q.q5 q.p7)))
  have hc188 := cset64CC_nat (ltBit t3c q.q3)
  have hw1 := cselCC_nat scC1 (ltBit q.q5 q.p7)
  have hc191 := cinc64CC_nat (cset64CC (ltBit t3c q.q3)) (ltBit q.q5 q.p7) (by rw [hc188]; by_cases h : ltBit t3c q.q3 = 0#1 <;> simp [h])
  have ha192 := add64_nat t3c q.q5
  have hc193 := cset64_nat (addCarry64 t3c q.q5)
  have ha194 := add64_nat (t3c + q.q5) (cselCC scC1 (ltBit q.q5 q.p7))
  have ha195 := adc64_nat (cinc64CC (cset64CC (ltBit t3c q.q3)) (ltBit q.q5 q.p7))
    (cset64 (addCarry64 t3c q.q5)) (addCarry64 (t3c + q.q5) (cselCC scC1 (ltBit q.q5 q.p7)))
  rw [← scC_val]
  have hexp : ∀ (x4 x5 w c0 c1 : Nat),
      (x4 + 2 ^ 64 * x5 + 2 ^ 128 * w) * (c0 + 2 ^ 64 * c1 + 2 ^ 128) =
      x4 * c0 +
      2 ^ 64 * (x4 * c1 + x5 * c0) +
      2 ^ 128 * (x4 + x5 * c1 + w * c0) +
      2 ^ 192 * (x5 + w * c1) +
      2 ^ 256 * w := by
    intro x4 x5 w c0 c1
    have h41 : x4 * (2 ^ 64 * c1) = 2 ^ 64 * (x4 * c1) := (Nat.mul_left_comm _ _ _).symm
    have h42 : x4 * 2 ^ 128 = 2 ^ 128 * x4 := Nat.mul_comm _ _
    have h50 : 2 ^ 64 * x5 * c0 = 2 ^ 64 * (x5 * c0) := Nat.mul_assoc _ _ _
    have h51 : 2 ^ 64 * x5 * (2 ^ 64 * c1) = 2 ^ 128 * (x5 * c1) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm x5, ← Nat.mul_assoc, (show 2 ^ 64 * 2 ^ 64 = 2 ^ 128 from (Nat.pow_add 2 64 64).symm)]
    have h52 : 2 ^ 64 * x5 * 2 ^ 128 = 2 ^ 192 * x5 := by
      rw [Nat.mul_right_comm, (show 2 ^ 64 * 2 ^ 128 = 2 ^ 192 from (Nat.pow_add 2 64 128).symm)]
    have hw0 : 2 ^ 128 * w * c0 = 2 ^ 128 * (w * c0) := Nat.mul_assoc _ _ _
    have hw1 : 2 ^ 128 * w * (2 ^ 64 * c1) = 2 ^ 192 * (w * c1) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm w, ← Nat.mul_assoc, (show 2 ^ 128 * 2 ^ 64 = 2 ^ 192 from (Nat.pow_add 2 128 64).symm)]
    have hw2 : 2 ^ 128 * w * 2 ^ 128 = 2 ^ 256 * w := by
      rw [Nat.mul_right_comm, (show 2 ^ 128 * 2 ^ 128 = 2 ^ 256 from (Nat.pow_add 2 128 128).symm)]
    simp only [Nat.add_mul, Nat.mul_add, h41, h42, h50, h51, h52, hw0, hw1, hw2]
    ac_rfl
  rw [hexp]
  have hww_le : (if ltBit q.q5 q.p7 = 0#1 then 1 else 0) ≤ 1 := by by_cases h : ltBit q.q5 q.p7 = 0#1 <;> simp [h]
  have hw3_le : (if ltBit t3c q.q3 = 0#1 then 1 else 0) ≤ 1 := by by_cases h : ltBit t3c q.q3 = 0#1 <;> simp [h]
  have h193_le := (addCarry64 t3c q.q5).isLt
  have h194_le := (addCarry64 (t3c + q.q5) (cselCC scC1 (ltBit q.q5 q.p7))).isLt
  have hr4_bnd : (adcSum64 (cinc64CC (cset64CC (ltBit t3c q.q3)) (ltBit q.q5 q.p7))
      (cset64 (addCarry64 t3c q.q5)) (addCarry64 (t3c + q.q5) (cselCC scC1 (ltBit q.q5 q.p7)))).toNat =
      (if ltBit t3c q.q3 = 0#1 then 1 else 0) + (if ltBit q.q5 q.p7 = 0#1 then 1 else 0) +
      (addCarry64 t3c q.q5).toNat + (addCarry64 (t3c + q.q5) (cselCC scC1 (ltBit q.q5 q.p7))).toNat ∧
      (adcSum64 (cinc64CC (cset64CC (ltBit t3c q.q3)) (ltBit q.q5 q.p7))
      (cset64 (addCarry64 t3c q.q5)) (addCarry64 (t3c + q.q5) (cselCC scC1 (ltBit q.q5 q.p7)))).toNat ≤ 4 := by
    clear hb h40 h41 h50 h51 hm40 hm41 hm50 hm51 ha161 hw168 ha165 ha174 hw176 ha178 ha181 hw0 ha185 hw187 hw1 ha192 ha194 hexp
    simp only [← n64_eq, ← zBit_eq] at hc188 hc191 hc193 ha195 hww_le hw3_le h193_le h194_le ⊢
    constructor <;> omega
  refine ⟨?_, hr4_bnd.2⟩
  let w1' := (if ltBit (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0))) q.q1 = 0#1 then 1 else 0)
  let w2' := (if ltBit t2d q.q2 = 0#1 then 1 else 0)
  let w3' := (if ltBit t3c q.q3 = 0#1 then 1 else 0)
  let ww := zBit (ltBit q.q5 q.p7)
  have hc0 : (q.q0 + q.q4 * scC0).toNat + 2 ^ 64 * (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0))).toNat + 2 ^ 128 * w1' =
      q.q0.toNat + 2 ^ 64 * q.q1.toNat + q.q4.toNat * scC0.toNat := by
    have t1 := congrArg (2 ^ 64 * ·) hw168
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t1
    clear hb h40 h41 h50 h51 hm41 hm50 hm51 ha165 ha174 hw176 ha178 ha181 hw0 ha185 hw187 hc188 hw1 hc191 ha192 hc193 ha194 ha195 hexp hww_le hw3_le h193_le h194_le hr4_bnd hw168
    dsimp only [w1'] at ⊢; simp only [← n64_eq, ← zBit_eq] at ha161 hm40 t1 ⊢; omega
  have hc1 : (q.q0 + q.q4 * scC0).toNat + 2 ^ 64 * (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0)) + q.q4 * scC1 + q.q5 * scC0).toNat +
      2 ^ 128 * t2d.toNat + 2 ^ 192 * w2' =
      q.q0.toNat + 2 ^ 64 * q.q1.toNat + 2 ^ 128 * q.q2.toNat +
      q.q4.toNat * scC0.toNat + 2 ^ 64 * (q.q4.toNat * scC1.toNat + q.q5.toNat * scC0.toNat) := by
    have t1 := congrArg (2 ^ 64 * ·) ha165
    have t2 := congrArg (2 ^ 64 * ·) ha174
    have t3 := congrArg (2 ^ 128 * ·) hw176
    have t4 := congrArg (2 ^ 64 * ·) hm41
    have t5 := congrArg (2 ^ 64 * ·) hm50
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t1 t2 t3 t4 t5
    clear hb h40 h41 h50 h51 hm40 hm41 hm50 hm51 ha161 hw168 ha165 ha174 hw176 ha178 ha181 hw0 ha185 hw187 hc188 hw1 hc191 ha192 hc193 ha194 ha195 hexp hww_le hw3_le h193_le h194_le hr4_bnd
    dsimp only [t2d, w1', w2'] at hc0 t1 t2 t3 t4 t5 ⊢; simp only [Nat.mul_add, ← n64_eq, ← zBit_eq] at hc0 t1 t2 t3 t4 t5 ⊢; omega
  have hc2 : (q.q0 + q.q4 * scC0).toNat + 2 ^ 64 * (adcSum64 q.q1 (hi64 q.q4 scC0) (addCarry64 q.q0 (q.q4 * scC0)) + q.q4 * scC1 + q.q5 * scC0).toNat +
      2 ^ 128 * (t2d + q.q4 + q.q5 * scC1 + cselCC scC0 (ltBit q.q5 q.p7)).toNat + 2 ^ 192 * t3c.toNat + 2 ^ 256 * w3' =
      q.q0.toNat + 2 ^ 64 * q.q1.toNat + 2 ^ 128 * q.q2.toNat + 2 ^ 192 * q.q3.toNat +
      q.q4.toNat * scC0.toNat + 2 ^ 64 * (q.q4.toNat * scC1.toNat + q.q5.toNat * scC0.toNat) +
      2 ^ 128 * (q.q4.toNat + q.q5.toNat * scC1.toNat + ww * scC0.toNat) := by
    have t1 := congrArg (2 ^ 128 * ·) ha178
    have t2 := congrArg (2 ^ 128 * ·) ha181
    have t3 := congrArg (2 ^ 128 * ·) ha185
    have t4 := congrArg (2 ^ 192 * ·) hw187
    have t5 := congrArg (2 ^ 128 * ·) hm51
    have t6 := congrArg (2 ^ 128 * ·) hw0
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t1 t2 t3 t4 t5 t6
    clear hb h40 h41 h50 h51 hm40 hm41 hm50 hm51 ha161 hw168 ha165 ha174 hw176 ha178 ha181 hw0 ha185 hw187 hc188 hw1 hc191 ha192 hc193 ha194 ha195 hexp hww_le hw3_le h193_le h194_le hr4_bnd hc0
    dsimp only [t2d, t3c, w2', w3', ww] at hc1 t1 t2 t3 t4 t5 t6 ⊢; simp only [Nat.mul_add, ← n64_eq, ← zBit_eq] at hc1 t1 t2 t3 t4 t5 t6 ⊢; omega
  have t1 := congrArg (2 ^ 192 * ·) ha192
  have t2 := congrArg (2 ^ 192 * ·) ha194
  have t3 := congrArg (2 ^ 192 * ·) hw1
  have t4 := congrArg (2 ^ 256 * ·) hr4_bnd.1
  simp only [Nat.mul_add, p2m, Nat.reduceAdd] at t1 t2 t3 t4
  clear hb h40 h41 h50 h51 hm40 hm41 hm50 hm51 ha161 hw168 ha165 ha174 hw176 ha178 ha181 hw0 ha185 hw187 hc188 hw1 hc191 ha192 hc193 ha194 ha195 hexp hww_le hw3_le h193_le h194_le hr4_bnd hc0 hc1
  dsimp only [t2d, t3c, w3', ww] at hc2 t1 t2 t3 t4 ⊢; simp only [Nat.mul_add, ← n64_eq, ← zBit_eq] at hc2 t1 t2 t3 t4 ⊢; omega

/-! ## Phase 4: Pass 3 reduction + final carry fold (`r0..r4` -> `Limbs4`) -/

def mulP4Fold (u0 u1 u2a u2 u3 : BitVec 64) (c208 : BitVec 1) : Limbs4 :=
  let mask := 0#64 - cset64 c208
  let f0   := mask &&& scC0
  let f1   := mask &&& scC1
  let f2   := mask &&& 1#64
  let t0   := f0 + u0
  let c215 := addCarry64 f0 u0
  let t1   := adcSum64 u1 f1 c215
  let c216 := adcCarry64 u1 f1 c215
  let t2   := cinc64 u2 c216
  let c218 := adcCarry64 u2a f2 c216
  let t3   := cinc64 u3 c218
  ⟨t0, t1, t2, t3⟩

def mulP4 (r : MulP3Out) : Limbs4 :=
  let m1   := r.r4 * scC1                       -- x15 (step 196)
  let h1   := hi64 r.r4 scC1                    -- x16 (step 197)
  let m0   := r.r4 * scC0                       -- x14 (step 198)
  let s1a  := m1 + r.r1                         -- x15 (step 199)
  let c199 := addCarry64 m1 r.r1
  let h0   := hi64 r.r4 scC0                    -- x17 (step 200)
  let k1   := cinc64 h1 c199                    -- x16 (step 201)
  let s2a  := r.r4 + r.r2                       -- x10 (step 202)
  let c202 := addCarry64 r.r4 r.r2
  let k202 := cset64 c202                       -- x13 (step 203)
  let u0   := m0 + r.r0                         -- x11 (step 204)
  let c204 := addCarry64 m0 r.r0
  let u1   := adcSum64 s1a h0 c204              -- x14 (step 205)
  let c205 := adcCarry64 s1a h0 c204
  let k2   := cinc64 k1 c205                    -- x15 (step 206)
  let u2a  := adcSum64 s2a k1 c205              -- x16 (step 207)
  let c207 := adcCarry64 s2a k1 c205
  let u3   := adcSum64 r.r3 k202 c207           -- x12 (step 208)
  let c208 := adcCarry64 r.r3 k202 c207
  let u2   := adcSum64 s2a k2 c208              -- x10 (step 210)
  mulP4Fold u0 u1 u2a u2 u3 c208

private theorem adcSum64_cinc64_eq (x y : BitVec 64) (c1 c2 : BitVec 1) :
    adcSum64 x (cinc64 y c1) c2 = adcSum64 x y c1 + (if c2 = 1#1 then 1#64 else 0#64) := by
  unfold adcSum64 cinc64
  rcases c1 with ⟨v1, hv1⟩; rcases c2 with ⟨v2, hv2⟩
  match v1, hv1, v2, hv2 with
  | 0, _, 0, _ => simp [BitVec.add_zero]
  | 0, _, 1, _ => simp [BitVec.add_zero]
  | 1, _, 0, _ => simp [BitVec.add_zero, BitVec.add_assoc]
  | 1, _, 1, _ => simp [BitVec.add_assoc]

private theorem mulP4Fold_zero (u0 u1 u2a u3 : BitVec 64) :
    (mulP4Fold u0 u1 u2a u2a u3 0#1).val =
      u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2a.toNat + 2 ^ 192 * u3.toNat := by
  unfold mulP4Fold Limbs4.val; dsimp only
  have hm : 0#64 - cset64 0#1 = 0#64 := by decide
  have hf0 : (0#64 - cset64 0#1) &&& scC0 = 0#64 := by decide
  have hf1 : (0#64 - cset64 0#1) &&& scC1 = 0#64 := by decide
  have hf2 : (0#64 - cset64 0#1) &&& 1#64 = 0#64 := by decide
  rw [hf0, hf1, hf2]
  have hc0 : addCarry64 0#64 u0 = 0#1 := by unfold addCarry64; simp [u0.isLt]
  have hc1 : adcCarry64 u1 0#64 (addCarry64 0#64 u0) = 0#1 := by rw [hc0]; unfold adcCarry64; simp [u1.isLt]
  have hc2 : adcCarry64 u2a 0#64 (adcCarry64 u1 0#64 (addCarry64 0#64 u0)) = 0#1 := by rw [hc1]; unfold adcCarry64; simp [u2a.isLt]
  rw [hc2, hc1, hc0]
  simp only [BitVec.zero_add, adcSum64, BitVec.add_zero, cinc64, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte,
    BitVec.setWidth_zero]
  omega

private theorem mulP4Fold_one (u0 u1 u2a u3 : BitVec 64) (hu3 : u3.toNat ≤ 1) :
    (mulP4Fold u0 u1 u2a (u2a + 1#64) u3 1#1).val + scN =
      u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2a.toNat + 2 ^ 192 * u3.toNat + 2 ^ 256 := by
  unfold mulP4Fold Limbs4.val; dsimp only
  have hf0 : (0#64 - cset64 1#1) &&& scC0 = scC0 := by decide
  have hf1 : (0#64 - cset64 1#1) &&& scC1 = scC1 := by decide
  have hf2 : (0#64 - cset64 1#1) &&& 1#64 = 1#64 := by decide
  rw [hf0, hf1, hf2]
  have ha0 := add64_nat scC0 u0
  have ha1 := adc64_nat u1 scC1 (addCarry64 scC0 u0)
  have ha2 := adc64_nat u2a 1#64 (adcCarry64 u1 scC1 (addCarry64 scC0 u0))
  have hc2_eq : cinc64 (u2a + 1#64) (adcCarry64 u1 scC1 (addCarry64 scC0 u0)) =
      adcSum64 u2a 1#64 (adcCarry64 u1 scC1 (addCarry64 scC0 u0)) := by
    unfold cinc64 adcSum64
    rcases (adcCarry64 u1 scC1 (addCarry64 scC0 u0)) with ⟨v, hv⟩
    match v, hv with | 0, _ => simp [BitVec.add_zero] | 1, _ => simp
  rw [hc2_eq]
  have ha3 := cinc64_nat u3 (adcCarry64 u2a 1#64 (adcCarry64 u1 scC1 (addCarry64 scC0 u0)))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right hu3 1) (by decide))
  have h256 := two256_eq
  rw [← scC_val] at h256
  have s1 := congrArg (2 ^ 64 * ·) ha1
  have s2 := congrArg (2 ^ 128 * ·) ha2
  have s3 := congrArg (2 ^ 192 * ·) ha3
  simp only [Nat.mul_add, p2m, Nat.reduceAdd, (show (1#64 : BitVec 64).toNat = 1 by decide), Nat.mul_one] at s1 s2 s3
  clear hu3 hf0 hf1 hf2 ha1 ha2 hc2_eq ha3
  simp only [← n64_eq, ← n1_eq] at ha0 s1 s2 s3 h256 ⊢; omega

private theorem p4_combine
    {r0 r1 r2 r3 r4 c0 c1 m0 h0 m1 h1 s1a ca199 k1 s2a ca202 k202 u0 ca204 u1 ca205 u2a ca207 u3 c208 : Nat}
    (hm0 : m0 + 2 ^ 64 * h0 = r4 * c0)
    (hm1 : m1 + 2 ^ 64 * h1 = r4 * c1)
    (ha199 : s1a + 2 ^ 64 * ca199 = m1 + r1)
    (hc201 : k1 = h1 + ca199)
    (ha202 : s2a + 2 ^ 64 * ca202 = r4 + r2)
    (hc203 : k202 = ca202)
    (ha204 : u0 + 2 ^ 64 * ca204 = m0 + r0)
    (ha205 : u1 + 2 ^ 64 * ca205 = s1a + h0 + ca204)
    (ha207 : u2a + 2 ^ 64 * ca207 = s2a + k1 + ca205)
    (ha208 : u3 + 2 ^ 64 * c208 = r3 + k202 + ca207) :
    u0 + 2 ^ 64 * u1 + 2 ^ 128 * u2a + 2 ^ 192 * u3 + 2 ^ 256 * c208 =
      (r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3) +
      (r4 * c0 + 2 ^ 64 * (r4 * c1) + 2 ^ 128 * r4) := by
  have h1 : u0 + 2 ^ 64 * u1 + 2 ^ 128 * ca205 + 2 ^ 128 * k1 = r0 + 2 ^ 64 * r1 + r4 * c0 + 2 ^ 64 * (r4 * c1) := by
    have s1 := congrArg (2 ^ 64 * ·) ha199
    have s2 := congrArg (2 ^ 64 * ·) ha205
    have s3 := congrArg (2 ^ 64 * ·) hm1
    have s4 := congrArg (2 ^ 128 * ·) hc201
    simp only [Nat.mul_add, p2m, Nat.reduceAdd] at s1 s2 s3 s4
    clear ha199 ha205 hm1 hc201 ha202 hc203 ha207 ha208
    omega
  have s5 := congrArg (2 ^ 128 * ·) ha202
  have s6 := congrArg (2 ^ 128 * ·) ha207
  have s7 := congrArg (2 ^ 192 * ·) hc203
  have s8 := congrArg (2 ^ 192 * ·) ha208
  simp only [Nat.mul_add, p2m, Nat.reduceAdd] at s5 s6 s7 s8
  clear hm0 hm1 ha199 hc201 ha202 hc203 ha204 ha205 ha207 ha208
  omega

private theorem u3_le_one {u3 r3 k202 ca202 ca207 : Nat}
    (h : u3 + 2 ^ 64 * 1 = r3 + k202 + ca207) (hk : k202 = ca202)
    (hr : r3 < 2 ^ 64) (hc1 : ca202 < 2) (hc2 : ca207 < 2) : u3 ≤ 1 := by omega

private theorem mulP4_finish
    {r0 r1 r2 r3 r4 u0 u1 u2a u2 u3 : BitVec 64} {c208 : BitVec 1}
    (hu2 : u2 = u2a + (if c208 = 1#1 then 1#64 else 0#64))
    (hu_sum : u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2a.toNat + 2 ^ 192 * u3.toNat + 2 ^ 256 * c208.toNat =
      (r0.toNat + 2 ^ 64 * r1.toNat + 2 ^ 128 * r2.toNat + 2 ^ 192 * r3.toNat) + r4.toNat * scC)
    (hu3 : c208 = 1#1 → u3.toNat ≤ 1) :
    ∃ k : Nat, (mulP4Fold u0 u1 u2a u2 u3 c208).val + k * scN =
      (r0.toNat + 2 ^ 64 * r1.toNat + 2 ^ 128 * r2.toNat + 2 ^ 192 * r3.toNat) + r4.toNat * scC := by
  rcases c208 with ⟨v, hv⟩
  match v, hv with
  | 0, hv' =>
    refine ⟨0, ?_⟩
    have h0 : BitVec.ofFin ⟨0, hv'⟩ = 0#1 := rfl
    rw [h0] at hu2 hu_sum ⊢
    have hu2_0 : u2 = u2a := by rw [hu2]; simp [BitVec.add_zero]
    rw [hu2_0, mulP4Fold_zero, Nat.zero_mul, Nat.add_zero]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] at hu_sum
    exact hu_sum
  | 1, hv' =>
    refine ⟨1, ?_⟩
    have h1 : BitVec.ofFin ⟨1, hv'⟩ = 1#1 := rfl
    rw [h1] at hu2 hu_sum hu3 ⊢
    have hu2_1 : u2 = u2a + 1#64 := by rw [hu2]; simp
    rw [hu2_1, Nat.one_mul, mulP4Fold_one u0 u1 u2a u3 (hu3 rfl)]
    simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.mul_one] at hu_sum
    exact hu_sum

theorem mulP4_val (r : MulP3Out) (hr4 : r.r4.toNat ≤ 4) :
    ∃ k : Nat, (mulP4 r).val + k * scN = r.loVal + r.r4.toNat * scC := by
  unfold MulP3Out.loVal
  have hm0 := mul64_nat r.r4 scC0
  have hm1 := mul64_nat r.r4 scC1
  have hh1 : (hi64 r.r4 scC1).toNat ≤ 4 := by
    have h2 : r.r4.toNat * scC1.toNat < 5 * 2 ^ 64 := by
      have := scC1.isLt; have := Nat.mul_le_mul hr4 (Nat.le_of_lt this); clear hm0 hm1; omega
    unfold hi64; rw [BitVec.toNat_ofNat]
    have h3 : r.r4.toNat * scC1.toNat / 2 ^ 64 < 5 := by clear hm0 hm1; omega
    rw [Nat.mod_eq_of_lt (by clear hm0 hm1; omega)]; clear hm0 hm1; omega
  have ha199 := add64_nat (r.r4 * scC1) r.r1
  have hc201 := cinc64_nat (hi64 r.r4 scC1) (addCarry64 (r.r4 * scC1) r.r1)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right hh1 1) (by decide))
  have ha202 := add64_nat r.r4 r.r2
  have hc203 := cset64_nat (addCarry64 r.r4 r.r2)
  have ha204 := add64_nat (r.r4 * scC0) r.r0
  have ha205 := adc64_nat (r.r4 * scC1 + r.r1) (hi64 r.r4 scC0) (addCarry64 (r.r4 * scC0) r.r0)
  let k1 := cinc64 (hi64 r.r4 scC1) (addCarry64 (r.r4 * scC1) r.r1)
  have ha207 := adc64_nat (r.r4 + r.r2) k1 (adcCarry64 (r.r4 * scC1 + r.r1) (hi64 r.r4 scC0) (addCarry64 (r.r4 * scC0) r.r0))
  have ha208 := adc64_nat r.r3 (cset64 (addCarry64 r.r4 r.r2))
    (adcCarry64 (r.r4 + r.r2) k1 (adcCarry64 (r.r4 * scC1 + r.r1) (hi64 r.r4 scC0) (addCarry64 (r.r4 * scC0) r.r0)))
  let c208 := adcCarry64 r.r3 (cset64 (addCarry64 r.r4 r.r2))
    (adcCarry64 (r.r4 + r.r2) k1 (adcCarry64 (r.r4 * scC1 + r.r1) (hi64 r.r4 scC0) (addCarry64 (r.r4 * scC0) r.r0)))
  let u0 := r.r4 * scC0 + r.r0
  let u1 := adcSum64 (r.r4 * scC1 + r.r1) (hi64 r.r4 scC0) (addCarry64 (r.r4 * scC0) r.r0)
  let u2a := adcSum64 (r.r4 + r.r2) k1 (adcCarry64 (r.r4 * scC1 + r.r1) (hi64 r.r4 scC0) (addCarry64 (r.r4 * scC0) r.r0))
  let u3 := adcSum64 r.r3 (cset64 (addCarry64 r.r4 r.r2))
    (adcCarry64 (r.r4 + r.r2) k1 (adcCarry64 (r.r4 * scC1 + r.r1) (hi64 r.r4 scC0) (addCarry64 (r.r4 * scC0) r.r0)))
  let k2 := cinc64 k1 (adcCarry64 (r.r4 * scC1 + r.r1) (hi64 r.r4 scC0) (addCarry64 (r.r4 * scC0) r.r0))
  let u2 := adcSum64 (r.r4 + r.r2) k2 c208
  have hu2_eq : u2 = u2a + (if c208 = 1#1 then 1#64 else 0#64) :=
    adcSum64_cinc64_eq (r.r4 + r.r2) k1 _ c208
  have hu_sum : u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2a.toNat + 2 ^ 192 * u3.toNat + 2 ^ 256 * c208.toNat =
      (r.r0.toNat + 2 ^ 64 * r.r1.toNat + 2 ^ 128 * r.r2.toNat + 2 ^ 192 * r.r3.toNat) +
      (r.r4.toNat * scC0.toNat + 2 ^ 64 * (r.r4.toNat * scC1.toNat) + 2 ^ 128 * r.r4.toNat) :=
    p4_combine hm0 hm1 ha199 hc201 ha202 hc203 ha204 ha205 ha207 ha208
  have hexp : r.r4.toNat * scC =
      r.r4.toNat * scC0.toNat + 2 ^ 64 * (r.r4.toNat * scC1.toNat) + 2 ^ 128 * r.r4.toNat := by
    rw [← scC_val, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm r.r4.toNat (2 ^ 64), Nat.mul_comm r.r4.toNat (2 ^ 128)]
  have hu_sum' : u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2a.toNat + 2 ^ 192 * u3.toNat + 2 ^ 256 * c208.toNat =
      (r.r0.toNat + 2 ^ 64 * r.r1.toNat + 2 ^ 128 * r.r2.toNat + 2 ^ 192 * r.r3.toNat) + r.r4.toNat * scC := by
    rw [hexp]; exact hu_sum
  have hfold : mulP4 r = mulP4Fold u0 u1 u2a u2 u3 c208 := rfl
  rw [hfold]
  exact mulP4_finish hu2_eq hu_sum' (fun hc1 => by
    change u3.toNat + 2 ^ 64 * c208.toNat = _ at ha208
    rw [hc1] at ha208
    exact u3_le_one ha208 hc203 r.r3.isLt (addCarry64 r.r4 r.r2).isLt
      (adcCarry64 (r.r4 + r.r2) k1 (adcCarry64 (r.r4 * scC1 + r.r1) (hi64 r.r4 scC0) (addCarry64 (r.r4 * scC0) r.r0))).isLt)

/-! ## Complete `ct_sc_mul` pure model = `scMul` -/

def mulModel (a b : Limbs4) : Limbs4 :=
  csRes (csRes (mulP4 (mulP3 (mulP2 (mulP1 a b)))))

private theorem add_mul_mod_scC (lo hi : Nat) :
    (lo + hi * scC) % scN = (lo + hi * 2 ^ 256) % scN := by
  have h256 : (2 ^ 256) % scN = scC % scN := by rw [two256_eq, Nat.add_mod_left]
  rw [Nat.add_mod lo (hi * scC), Nat.add_mod lo (hi * 2 ^ 256),
      Nat.mul_mod hi scC, Nat.mul_mod hi (2 ^ 256), h256]

private theorem mulModel_aux (a b : Limbs4) (p : MulP1Out) (q : MulP2Out) (r : MulP3Out) (t : Limbs4)
    (hp : p.val = a.val * b.val)
    (hq : q.val = (p.p0.toNat + 2 ^ 64 * p.p1.toNat + 2 ^ 128 * p.p2.toNat + 2 ^ 192 * p.p3.toNat) +
        (p.p4.toNat + 2 ^ 64 * p.p5.toNat + 2 ^ 128 * p.p6.toNat + 2 ^ 192 * p.p7.toNat) * scC)
    (hr : r.val = q.loVal + q.hiVal * scC)
    (k : Nat) (ht : t.val + k * scN = r.loVal + r.r4.toNat * scC) :
    csRes (csRes t) = scMul a b := by
  have hq_mod : q.val % scN = p.val % scN := by
    have hp_split : p.val =
        (p.p0.toNat + 2 ^ 64 * p.p1.toNat + 2 ^ 128 * p.p2.toNat + 2 ^ 192 * p.p3.toNat) +
        (p.p4.toNat + 2 ^ 64 * p.p5.toNat + 2 ^ 128 * p.p6.toNat + 2 ^ 192 * p.p7.toNat) * 2 ^ 256 := by
      unfold MulP1Out.val
      simp only [← n64_eq]; omega
    rw [hq, hp_split]; exact add_mul_mod_scC _ _
  have hr_mod : r.val % scN = q.val % scN := by
    have hq_split : q.val = q.loVal + q.hiVal * 2 ^ 256 := by
      unfold MulP2Out.val; rw [Nat.mul_comm]
    rw [hr, hq_split]; exact add_mul_mod_scC _ _
  have ht_mod : t.val % scN = r.val % scN := by
    have h1 : (t.val + k * scN) % scN = t.val % scN := Nat.add_mul_mod_self_right _ _ _
    have hr_split : r.val = r.loVal + r.r4.toNat * 2 ^ 256 := by
      unfold MulP3Out.val; rw [Nat.mul_comm]
    rw [← h1, ht, hr_split]; exact add_mul_mod_scC _ _
  have hmod : t.val % scN = (a.val * b.val) % scN := by
    rw [ht_mod, hr_mod, hq_mod, hp]
  have ht_lt : t.val < 2 * scN := by
    have h1 := Limbs4.val_lt t
    have h2 : 2 ^ 256 < 2 * scN := by unfold scN; decide
    exact Nat.lt_trans h1 h2
  have hcs1_val : (csRes t).val = t.val % scN := by
    rw [csRes_val]
    by_cases h : t.val < scN
    · simp only [h, ↓reduceIte]
      exact (Nat.mod_eq_of_lt h).symm
    · simp only [h, ↓reduceIte]
      have hge : scN ≤ t.val := Nat.le_of_not_lt h
      have hlt : t.val - scN < scN := by
        clear hp hq hr ht hq_mod hr_mod ht_mod hmod h; omega
      have hmod1 : (t.val - scN) % scN = t.val % scN := by
        rw [← Nat.add_mod_right (t.val - scN) scN, Nat.sub_add_cancel hge]
      rw [← hmod1]; exact (Nat.mod_eq_of_lt hlt).symm
  have hcs1_lt : (csRes t).val < scN := by
    rw [hcs1_val]; exact Nat.mod_lt _ (by unfold scN; decide)
  have hcs2_val : (csRes (csRes t)).val = (csRes t).val := by
    rw [csRes_val]
    simp [hcs1_lt]
  apply Limbs4.eq_of_val_eq
  have hsc : (scMul a b).val = (a.val * b.val) % scN := by
    rw [← ScLimbs.toNat_eq_val, (scMul_spec a b).1, ScLimbs.toNat_eq_val, ScLimbs.toNat_eq_val]
  rw [hcs2_val, hcs1_val, hmod, hsc]

theorem mulModel_eq_scMul (a b : Limbs4) : mulModel a b = scMul a b := by
  unfold mulModel
  have hp := mulP1_val a b
  have hq := mulP2_val (mulP1 a b)
  obtain ⟨hr, hr4⟩ := mulP3_val (mulP2 (mulP1 a b))
  obtain ⟨k, ht⟩ := mulP4_val (mulP3 (mulP2 (mulP1 a b))) hr4
  exact mulModel_aux a b _ _ _ _ hp hq hr k ht

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.MulMath
end
