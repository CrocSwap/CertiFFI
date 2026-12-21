/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep

/-! Pure limb-level algebra for Clang's conditional subtract-`scN` (`t + scC` carry chain),
shared by `ct_sc_add` and `ct_sc_from_bytes`. -/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN

open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep

set_option autoImplicit false

def carryFlag (b : Bool) : BitVec 64 := if b then 0#64 else -1#64

theorem carryPropStep (d K : BitVec 64) (hK : K.toNat + 1 < 2^64) (b : Bool) :
    let x := carryFlag b
    let sum := d + x
    let ca := addCarry64 d x
    let x' := if ca = 1#1 then x + 1#64 else x
    let cb := addCarry64 sum (K + 1#64)
    let x'' := if cb = 1#1 then x' else x' - 1#64
    x'' = carryFlag (decide (d.toNat + K.toNat + (if b then 1 else 0) ≥ 2^64)) := by
  have hd := d.isLt; have hKv := K.isLt
  have hK1 : (K + 1#64).toNat = K.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  cases b
  · simp only [carryFlag, Bool.false_eq_true, ↓reduceIte, addCarry64]
    have hm1 : (-1#64 : BitVec 64).toNat = 2^64 - 1 := by decide
    by_cases hd0 : d.toNat = 0
    · have hdeq : d = 0#64 := BitVec.eq_of_toNat_eq hd0
      subst hdeq
      have hca : (if (0#64 : BitVec 64).toNat + (-1#64 : BitVec 64).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by decide
      have hsum : ((0#64 : BitVec 64) + -1#64).toNat = 2^64 - 1 := by decide
      have hcb : (if ((0#64 : BitVec 64) + -1#64).toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
        rw [hsum, hK1]; rw [ite_eq_left (by omega)]
      rw [hca, hcb]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
      have hge : ¬ ((0#64 : BitVec 64).toNat + K.toNat + 0 ≥ 2^64) := by simp only [BitVec.toNat_ofNat]; omega
      rw [decide_eq_false hge]; rfl
    · have hca : (if d.toNat + (-1#64 : BitVec 64).toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
        rw [hm1]; rw [ite_eq_left (by omega)]
      have hsum : (d + -1#64).toNat = d.toNat - 1 := by rw [BitVec.toNat_add, hm1]; omega
      rw [hca]; simp only [↓reduceIte, show (-1#64 : BitVec 64) + 1#64 = 0#64 by decide]
      by_cases hge : d.toNat + K.toNat ≥ 2^64
      · have hcb : (if (d + -1#64).toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
          rw [hsum, hK1]; rw [ite_eq_left (by omega)]
        rw [hcb]; simp [hge]
      · have hcb : (if (d + -1#64).toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
          rw [hsum, hK1]; rw [ite_eq_right (by omega)]
        rw [hcb]; simp [hge]
  · simp only [carryFlag, ↓reduceIte, addCarry64]
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    have hca : (if d.toNat + (0#64 : BitVec 64).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
      rw [h0]; rw [ite_eq_right (by omega)]
    have hsum : d + 0#64 = d := BitVec.add_zero d
    rw [hca, hsum]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
    by_cases hge : d.toNat + K.toNat + 1 ≥ 2^64
    · have hcb : (if d.toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
        rw [hK1]; rw [ite_eq_left (by omega)]
      rw [hcb]; simp [hge]
    · have hcb : (if d.toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
        rw [hK1]; rw [ite_eq_right (by omega)]
      rw [hcb]; simp [hge]

def csB0 (t : Limbs4) : Bool := decide (t.d0.toNat + scC0.toNat ≥ 2^64)
def csB1 (t : Limbs4) : Bool := decide (t.d1.toNat + scC1.toNat + (if csB0 t then 1 else 0) ≥ 2^64)
def csB2 (t : Limbs4) : Bool := decide (t.d2.toNat + scC2.toNat + (if csB1 t then 1 else 0) ≥ 2^64)
def csB3 (t : Limbs4) : Bool := decide (t.d3.toNat + 0 + (if csB2 t then 1 else 0) ≥ 2^64)

def csU0 (t : Limbs4) : BitVec 64 := t.d0 + scC0
def csU1 (t : Limbs4) : BitVec 64 := (t.d1 + carryFlag (csB0 t)) + (scC1 + 1#64)
def csU2 (t : Limbs4) : BitVec 64 := (t.d2 + carryFlag (csB1 t)) + 2#64
def csU3 (t : Limbs4) : BitVec 64 := (t.d3 + carryFlag (csB2 t)) + 1#64

def csRes (t : Limbs4) : Limbs4 :=
  if csB3 t then Limbs4.mk (csU0 t) (csU1 t) (csU2 t) (csU3 t) else t

theorem csB3_eq (t : Limbs4) : csB3 t = decide (¬ (t.val < scN)) := by
  have h0 := t.d0.isLt; have h1 := t.d1.isLt; have h2 := t.d2.isLt; have h3 := t.d3.isLt
  have hC0 : scC0.toNat = 0x402DA1732FC9BEBF := by decide +kernel
  have hC1 : scC1.toNat = 0x4551231950B75FC4 := by decide +kernel
  have hC2 : scC2.toNat = 1 := by decide +kernel
  have hN : scN = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 := by decide +kernel
  unfold csB3 csB2 csB1 csB0 Limbs4.val
  rw [hC0, hC1, hC2, hN]
  by_cases c0 : t.d0.toNat + 0x402DA1732FC9BEBF ≥ 2^64
  · simp only [c0, decide_true, ↓reduceIte]
    by_cases c1 : t.d1.toNat + 0x4551231950B75FC4 + 1 ≥ 2^64
    · simp only [c1, decide_true, ↓reduceIte]
      by_cases c2 : t.d2.toNat + 1 + 1 ≥ 2^64
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : t.d3.toNat + 0 + 1 ≥ 2^64 <;> simp [c3] <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]; simp; omega
    · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : t.d2.toNat + 1 + 0 ≥ 2^64
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : t.d3.toNat + 0 + 1 ≥ 2^64 <;> simp [c3] <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]; simp; omega
  · simp only [c0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : t.d1.toNat + 0x4551231950B75FC4 + 0 ≥ 2^64
    · simp only [c1, decide_true, ↓reduceIte]
      by_cases c2 : t.d2.toNat + 1 + 1 ≥ 2^64
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : t.d3.toNat + 0 + 1 ≥ 2^64 <;> simp [c3] <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]; simp; omega
    · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : t.d2.toNat + 1 + 0 ≥ 2^64
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : t.d3.toNat + 0 + 1 ≥ 2^64 <;> simp [c3] <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]; simp; omega

private theorem add_carryFlag_plus1 (d K : BitVec 64) (hK : K.toNat + 1 < 2^64) (b : Bool) :
    ((d + carryFlag b) + (K + 1#64)).toNat +
      (if decide (d.toNat + K.toNat + (if b then 1 else 0) ≥ 2^64) then 2^64 else 0) =
    d.toNat + K.toNat + (if b then 1 else 0) := by
  have hd := d.isLt; have hKv := K.isLt
  have hm1 : (-1#64 : BitVec 64).toNat = 2^64 - 1 := by decide
  have hK1 : (K + 1#64).toNat = K.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  cases b
  · simp only [carryFlag, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hsum : (d + -1#64).toNat = if d.toNat = 0 then 2^64 - 1 else d.toNat - 1 := by
      rw [BitVec.toNat_add, hm1]; by_cases hz : d.toNat = 0 <;> simp [hz] <;> omega
    rw [BitVec.toNat_add, hsum, hK1]
    by_cases hge : d.toNat + K.toNat ≥ 2^64
    · rw [decide_eq_true hge]; simp only [↓reduceIte]; have hnz : d.toNat ≠ 0 := by omega
      simp only [hnz, ↓reduceIte]; omega
    · rw [decide_eq_false hge]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hz : d.toNat = 0 <;> simp only [hz, ↓reduceIte] <;> omega
  · simp only [carryFlag, ↓reduceIte, BitVec.add_zero]
    rw [BitVec.toNat_add, hK1]
    by_cases hge : d.toNat + K.toNat + 1 ≥ 2^64 <;> simp [hge] <;> omega

private theorem csRes_lin (u0 u1 u2 u3 d0 d1 d2 d3 b0 b1 b2 : Nat)
    (h0 : u0 + b0 * 2^64 = d0 + 0x402DA1732FC9BEBF)
    (h1 : u1 + b1 * 2^64 = d1 + 0x4551231950B75FC4 + b0)
    (h2 : u2 + b2 * 2^64 = d2 + 1 + b1)
    (h3 : u3 + 2^64 = d3 + b2) :
    u0 + u1 * 2^64 + u2 * 2^128 + u3 * 2^192 =
    d0 + d1 * 2^64 + d2 * 2^128 + d3 * 2^192 -
      0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 := by
  omega

private theorem cs_e0 (t : Limbs4) :
    (csU0 t).toNat + (if csB0 t then 1 else 0) * 2^64 = t.d0.toNat + 0x402DA1732FC9BEBF := by
  have hd0 := t.d0.isLt
  have hC0 : scC0.toNat = 0x402DA1732FC9BEBF := by decide +kernel
  unfold csU0 csB0; rw [BitVec.toNat_add, hC0]
  by_cases c : t.d0.toNat + 0x402DA1732FC9BEBF ≥ 2^64
  · rw [decide_eq_true c]; simp only [↓reduceIte]; omega
  · rw [decide_eq_false c]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem cs_e1 (t : Limbs4) :
    (csU1 t).toNat + (if csB1 t then 1 else 0) * 2^64 =
      t.d1.toNat + 0x4551231950B75FC4 + (if csB0 t then 1 else 0) := by
  have hC1 : scC1.toNat = 0x4551231950B75FC4 := by decide +kernel
  have h : (csU1 t).toNat + (if csB1 t then 2^64 else 0) =
      t.d1.toNat + scC1.toNat + (if csB0 t then 1 else 0) :=
    add_carryFlag_plus1 t.d1 scC1 (by decide +kernel) (csB0 t)
  rw [hC1] at h
  cases hb1 : csB1 t <;> simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

private theorem cs_e2 (t : Limbs4) :
    (csU2 t).toNat + (if csB2 t then 1 else 0) * 2^64 =
      t.d2.toNat + 1 + (if csB1 t then 1 else 0) := by
  have hC2 : scC2.toNat = 1 := by decide +kernel
  have h := add_carryFlag_plus1 t.d2 scC2 (by decide +kernel) (csB1 t)
  have h2 : scC2 + 1#64 = 2#64 := by decide
  rw [h2] at h
  change (csU2 t).toNat + (if csB2 t then 2^64 else 0) = t.d2.toNat + scC2.toNat + (if csB1 t then 1 else 0) at h
  rw [hC2] at h
  cases hb2 : csB2 t <;> simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

private theorem cs_e3 (t : Limbs4) (hlt : ¬ (t.val < scN)) :
    (csU3 t).toNat + 2^64 = t.d3.toNat + (if csB2 t then 1 else 0) := by
  have h := add_carryFlag_plus1 t.d3 0#64 (by decide +kernel) (csB2 t)
  have h1 : (0#64 : BitVec 64) + 1#64 = 1#64 := by decide
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h1, h0n] at h
  have hb3 : csB3 t = true := by rw [csB3_eq]; simp [hlt]
  unfold csB3 at hb3
  rw [hb3] at h; simp only [↓reduceIte, Nat.add_zero] at h; exact h

theorem csRes_val (t : Limbs4) :
    (csRes t).val = if t.val < scN then t.val else t.val - scN := by
  have hN : scN = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 := by decide +kernel
  unfold csRes
  rw [csB3_eq]
  by_cases hlt : t.val < scN
  · simp [hlt]
  · rw [decide_eq_true hlt, ite_eq_right hlt]; simp only [↓reduceIte, Limbs4.val]
    rw [hN]
    exact csRes_lin _ _ _ _ _ _ _ _ _ _ _ (cs_e0 t) (cs_e1 t) (cs_e2 t) (cs_e3 t hlt)

theorem csRes_eq_scCondSubN (t : Limbs4) : csRes t = (scCondSubN t).1 := by
  apply Limbs4.eq_of_val_eq
  have hspec := (scCondSubN_spec t).1
  rw [ScLimbs.toNat_eq_val, ScLimbs.toNat_eq_val] at hspec
  have hlt256 : t.val < 2^256 := t.val_lt
  have h2N : 2^256 < 2 * scN := two256_lt_two_scN
  rw [csRes_val, hspec]
  by_cases hlt : t.val < scN
  · simp only [hlt, ↓reduceIte]; exact (Nat.mod_eq_of_lt hlt).symm
  · simp only [hlt, ↓reduceIte]
    have hge : scN ≤ t.val := by omega
    have hsub_lt : t.val - scN < scN := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
end
