/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScAddBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math

/-! Phase 2 joined proof for `ct_sc_add` (55 words, straight-line, aliasing-safe):
joins the D2936-generated `CtScAddBlocks.block0` directly to `Scalar.Math.scAdd`
with full AAPCS64 callee-saved register, `SP_EL0`, and memory-frame preservation. -/

open IsaWitness.Release.Export.KitL1 (onGpr)
open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScAdd

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScAdd
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScAddBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Sail ArmFull

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-! ## Pure Phase-1 (`a + b + ov1 * scC`) algebra -/

private theorem bit1 (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have h := b.isLt
  by_cases h0 : b.toNat = 0
  · left; exact BitVec.eq_of_toNat_eq h0
  · right; exact BitVec.eq_of_toNat_eq (by change b.toNat = 1; omega)

private def s0 (a b : Limbs4) : BitVec 64 := b.d0 + a.d0
private def c0 (a b : Limbs4) : BitVec 1  := addCarry64 b.d0 a.d0
private def s1 (a b : Limbs4) : BitVec 64 := b.d1 + a.d1 + (c0 a b).setWidth 64
private def c1 (a b : Limbs4) : BitVec 1  := adcCarry64 b.d1 a.d1 (c0 a b)
private def s2 (a b : Limbs4) : BitVec 64 := b.d2 + a.d2 + (c1 a b).setWidth 64
private def c2 (a b : Limbs4) : BitVec 1  := adcCarry64 b.d2 a.d2 (c1 a b)
private def c3 (a b : Limbs4) : BitVec 1  := adcCarry64 b.d3 a.d3 (c2 a b)

private def mC0 (a b : Limbs4) : BitVec 64 := if c3 a b = 1#1 then scC0 else 0#64
private def mC1 (a b : Limbs4) : BitVec 64 := if c3 a b = 1#1 then scC1 else 0#64
private def mC2 (a b : Limbs4) : BitVec 64 := if c3 a b = 1#1 then 1#64 else 0#64

private def t0 (a b : Limbs4) : BitVec 64 := mC0 a b + s0 a b
private def k0 (a b : Limbs4) : BitVec 1  := addCarry64 (mC0 a b) (s0 a b)
private def t1 (a b : Limbs4) : BitVec 64 := s1 a b + mC1 a b + (k0 a b).setWidth 64
private def k1 (a b : Limbs4) : BitVec 1  := adcCarry64 (s1 a b) (mC1 a b) (k0 a b)
private def t2 (a b : Limbs4) : BitVec 64 := s2 a b + mC2 a b + (k1 a b).setWidth 64
private def k2 (a b : Limbs4) : BitVec 1  := adcCarry64 (s2 a b) (mC2 a b) (k1 a b)
private def t3 (a b : Limbs4) : BitVec 64 :=
  (b.d3 + a.d3) + (if c2 a b = 1#1 then 1#64 else 0#64) + (k2 a b).setWidth 64

private def tLimbs (a b : Limbs4) : Limbs4 := ⟨t0 a b, t1 a b, t2 a b, t3 a b⟩

private theorem add_split64 (x y : BitVec 64) :
    (x + y).toNat + (addCarry64 x y).toNat * 2^64 = x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  unfold addCarry64; rw [BitVec.toNat_add]
  by_cases h : x.toNat + y.toNat ≥ 2^64 <;> simp [h] <;> omega

private theorem adc_split64 (x y : BitVec 64) (c : BitVec 1) :
    (x + y + c.setWidth 64).toNat + (adcCarry64 x y c).toNat * 2^64 =
    x.toNat + y.toNat + c.toNat := by
  have hx := x.isLt; have hy := y.isLt; have hc := c.isLt
  unfold adcCarry64; simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
  by_cases h : x.toNat + y.toNat + c.toNat ≥ 2^64 <;> simp [h] <;> omega

private theorem phase1_lin (s0 s1 s2 s3 c0 c1 c2 c3 t0 t1 t2 t3 k0 k1 k2 k3 a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (hs0 : s0 + c0 * 2^64 = b0 + a0)
    (hs1 : s1 + c1 * 2^64 = b1 + a1 + c0)
    (hs2 : s2 + c2 * 2^64 = b2 + a2 + c1)
    (hs3 : s3 + c3 * 2^64 = b3 + a3 + c2)
    (ht0 : t0 + k0 * 2^64 = c3 * 0x402DA1732FC9BEBF + s0)
    (ht1 : t1 + k1 * 2^64 = s1 + c3 * 0x4551231950B75FC4 + k0)
    (ht2 : t2 + k2 * 2^64 = s2 + c3 * 1 + k1)
    (ht3 : t3 + k3 * 2^64 = s3 + k2) :
    t0 + t1 * 2^64 + t2 * 2^128 + t3 * 2^192 + k3 * 2^256 +
      c3 * 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 =
    (a0 + a1 * 2^64 + a2 * 2^128 + a3 * 2^192) +
    (b0 + b1 * 2^64 + b2 * 2^128 + b3 * 2^192) := by
  omega

private theorem tLimbs_val {a b : Limbs4} (ha : a.val < scN) (hb : b.val < scN) :
    (tLimbs a b).val + (c3 a b).toNat * scN = a.val + b.val := by
  have hs0 := add_split64 b.d0 a.d0
  have hs1 := adc_split64 b.d1 a.d1 (c0 a b)
  have hs2 := adc_split64 b.d2 a.d2 (c1 a b)
  have hs3 := adc_split64 b.d3 a.d3 (c2 a b)
  have hC0 : scC0.toNat = 0x402DA1732FC9BEBF := by decide +kernel
  have hC1 : scC1.toNat = 0x4551231950B75FC4 := by decide +kernel
  have hN : scN = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 := by decide +kernel
  have hmC0 : (mC0 a b).toNat = (c3 a b).toNat * 0x402DA1732FC9BEBF := by
    unfold mC0; rcases bit1 (c3 a b) with h | h <;> rw [h] <;> simp [hC0]
  have hmC1 : (mC1 a b).toNat = (c3 a b).toNat * 0x4551231950B75FC4 := by
    unfold mC1; rcases bit1 (c3 a b) with h | h <;> rw [h] <;> simp [hC1]
  have hmC2 : (mC2 a b).toNat = (c3 a b).toNat * 1 := by
    unfold mC2; rcases bit1 (c3 a b) with h | h <;> rw [h] <;> simp
  have ht0 : (t0 a b).toNat + (k0 a b).toNat * 2^64 = (c3 a b).toNat * 0x402DA1732FC9BEBF + (s0 a b).toNat := by
    have h := add_split64 (mC0 a b) (s0 a b); rw [hmC0] at h; exact h
  have ht1 : (t1 a b).toNat + (k1 a b).toNat * 2^64 = (s1 a b).toNat + (c3 a b).toNat * 0x4551231950B75FC4 + (k0 a b).toNat := by
    have h := adc_split64 (s1 a b) (mC1 a b) (k0 a b); rw [hmC1] at h; exact h
  have ht2 : (t2 a b).toNat + (k2 a b).toNat * 2^64 = (s2 a b).toNat + (c3 a b).toNat * 1 + (k1 a b).toNat := by
    have h := adc_split64 (s2 a b) (mC2 a b) (k1 a b); rw [hmC2] at h; exact h
  have hc2_eq : (if c2 a b = 1#1 then 1#64 else 0#64) = (c2 a b).setWidth 64 := by
    rcases bit1 (c2 a b) with h | h <;> rw [h] <;> decide
  let k3 : Nat := if (b.d3 + a.d3 + (c2 a b).setWidth 64).toNat + (k2 a b).toNat ≥ 2^64 then 1 else 0
  have ht3 : (t3 a b).toNat + k3 * 2^64 = (b.d3 + a.d3 + (c2 a b).setWidth 64).toNat + (k2 a b).toNat := by
    have h1 := (b.d3 + a.d3 + (c2 a b).setWidth 64).isLt
    have h2 := (k2 a b).isLt
    unfold t3; rw [hc2_eq, BitVec.toNat_add, BitVec.toNat_setWidth]
    dsimp only [k3]
    have hk2_mod : (k2 a b).toNat % 2^64 = (k2 a b).toNat := Nat.mod_eq_of_lt (by omega)
    rw [hk2_mod]
    by_cases h : (b.d3 + a.d3 + (c2 a b).setWidth 64).toNat + (k2 a b).toNat ≥ 2^64
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  have hmain := phase1_lin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k3 _ _ _ _ _ _ _ _
    hs0 hs1 hs2 hs3 ht0 ht1 ht2 ht3
  have hk3_0 : k3 = 0 := by
    rcases bit1 (c3 a b) with h0 | h1
    · have hk0_0 : k0 a b = 0#1 := by
        unfold k0 addCarry64 mC0; rw [h0]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte, BitVec.toNat_ofNat]
        have := (s0 a b).isLt; rw [ite_eq_right (by omega)]
      have hk1_0 : k1 a b = 0#1 := by
        unfold k1 adcCarry64 mC1; rw [h0, hk0_0]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte, BitVec.toNat_ofNat]
        have := (s1 a b).isLt; rw [ite_eq_right (by omega)]
      have hk2_0 : k2 a b = 0#1 := by
        unfold k2 adcCarry64 mC2; rw [h0, hk1_0]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte, BitVec.toNat_ofNat]
        have := (s2 a b).isLt; rw [ite_eq_right (by omega)]
      dsimp only [k3]; rw [hk2_0]; simp only [BitVec.toNat_ofNat]
      have := (b.d3 + a.d3 + (c2 a b).setWidth 64).isLt; rw [ite_eq_right (by omega)]
    · change _ + _ + _ + _ + _ + (c3 a b).toNat * _ = _ at hmain; rw [h1] at hmain; simp only [BitVec.toNat_ofNat] at hmain
      have hbd : a.val + b.val < 2 * scN := by omega
      have h2N : 2^256 < 2 * scN := two256_lt_two_scN
      have hNlt : scN < 2^256 := scN_lt_256
      unfold Limbs4.val at hbd; rw [hN] at hbd h2N hNlt
      omega
  rw [hk3_0, Nat.zero_mul, Nat.add_zero] at hmain
  simp only [tLimbs, Limbs4.val]; rw [hN]; exact hmain

private theorem csRes_tLimbs_eq_scAdd {a b : Limbs4} (ha : a.val < scN) (hb : b.val < scN) :
    csRes (tLimbs a b) = scAdd a b := by
  apply Limbs4.eq_of_val_eq
  have hcanA : ScLimbs.Canonical a := by unfold ScLimbs.Canonical; rw [ScLimbs.toNat_eq_val]; exact ha
  have hcanB : ScLimbs.Canonical b := by unfold ScLimbs.Canonical; rw [ScLimbs.toNat_eq_val]; exact hb
  have hspec := (scAdd_spec hcanA hcanB).1
  rw [ScLimbs.toNat_eq_val, ScLimbs.toNat_eq_val, ScLimbs.toNat_eq_val] at hspec
  have ht := tLimbs_val ha hb
  have hres := csRes_val (tLimbs a b)
  rw [hres, hspec]
  have hc3_le : (c3 a b).toNat ≤ 1 := by have := (c3 a b).isLt; omega
  by_cases hlt : (tLimbs a b).val < scN
  · simp only [hlt, ↓reduceIte]
    have hmod : (a.val + b.val) % scN = (tLimbs a b).val := by
      rw [← ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    exact hmod.symm
  · simp only [hlt, ↓reduceIte]
    have hlt2 : (tLimbs a b).val - scN < scN := by omega
    have hmod : (a.val + b.val) % scN = (tLimbs a b).val - scN := by
      rw [← ht, Nat.add_mul_mod_self_right, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
    exact hmod.symm

/-! ## Pure symbolic evaluation of `CtScAddBlocks.block0_out` -/

private theorem g_untouched (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r < 8 ∨ 18 ≤ r) :
    (b0_g_2 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr ∧
    (b0_g_4 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr ∧
    (b0_g_9 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr ∧
    (b0_g_50 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr ∧
    (b0_g_53 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
  have h1  : (b0_g_1  base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_1; rw [gpr_set_ne hr (by omega), gpr_set_ne hr (by omega)]
  have h2  : (b0_g_2  base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_2; rw [gpr_set_ne hr (by omega), h1]
  have h3  : (b0_g_3  base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_3; rw [gpr_set_ne hr (by omega), gpr_set_ne hr (by omega), h2]
  have h4  : (b0_g_4  base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_4; rw [gpr_set_ne hr (by omega), h3]
  have h5  : (b0_g_5  base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_5; rw [gpr_set_ne hr (by omega), gpr_set_ne hr (by omega), h4]
  have h6  : (b0_g_6  base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_6; rw [gpr_set_ne hr (by omega), h5]
  have h7  : (b0_g_7  base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_7; rw [gpr_set_ne hr (by omega), h6]
  have h8  : (b0_g_8  base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_8; rw [gpr_set_ne hr (by omega), h7]
  have h9  : (b0_g_9  base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_9; rw [gpr_set_ne hr (by omega), h8]
  have h10 : (b0_g_10 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_10; rw [gpr_set_ne hr (by omega), gpr_set_ne hr (by omega), h9]
  have h11 : (b0_g_11 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_11; rw [gpr_set_ne hr (by omega), h10]
  have h12 : (b0_g_12 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_12; rw [gpr_set_ne hr (by omega), h11]
  have h13 : (b0_g_13 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_13; rw [gpr_set_ne hr (by omega), h12]
  have h14 : (b0_g_14 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_14; rw [gpr_set_ne hr (by omega), h13]
  have h15 : (b0_g_15 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_15; rw [gpr_set_ne hr (by omega), h14]
  have h16 : (b0_g_16 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_16; rw [gpr_set_ne hr (by change r ≠ 11; omega), h15]
  have h17 : (b0_g_17 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_17; rw [gpr_set_ne hr (by omega), h16]
  have h18 : (b0_g_18 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_18; rw [gpr_set_ne hr (by omega), h17]
  have h19 : (b0_g_19 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_19; rw [gpr_set_ne hr (by change r ≠ 12; omega), h18]
  have h20 : (b0_g_20 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_20; rw [gpr_set_ne hr (by omega), h19]
  have h21 : (b0_g_21 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_21; rw [gpr_set_ne hr (by omega), h20]
  have h22 : (b0_g_22 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_22; rw [gpr_set_ne hr (by omega), h21]
  have h23 : (b0_g_23 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_23; rw [gpr_set_ne hr (by change r ≠ 17; omega), h22]
  have h24 : (b0_g_24 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_24; rw [gpr_set_ne hr (by change r ≠ 16; omega), h23]
  have h25 : (b0_g_25 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_25; rw [gpr_set_ne hr (by omega), h24]
  have h26 : (b0_g_26 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_26; rw [gpr_set_ne hr (by omega), h25]
  have h27 : (b0_g_27 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_27; rw [gpr_set_ne hr (by omega), h26]
  have h28 : (b0_g_28 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_28; rw [gpr_set_ne hr (by omega), h27]
  have h29 : (b0_g_29 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_29; rw [gpr_set_ne hr (by omega), h28]
  have h30 : (b0_g_30 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_30; rw [gpr_set_ne hr (by omega), h29]
  have h31 : (b0_g_31 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_31; rw [gpr_set_ne hr (by omega), h30]
  have h32 : (b0_g_32 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_32; rw [gpr_set_ne hr (by omega), h31]
  have h33 : (b0_g_33 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_33; rw [gpr_set_ne hr (by omega), h32]
  have h34 : (b0_g_34 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_34; rw [gpr_set_ne hr (by omega), h33]
  have h35 : (b0_g_35 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_35; rw [gpr_set_ne hr (by omega), h34]
  have h36 : (b0_g_36 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_36; rw [gpr_set_ne hr (by change r ≠ 13; omega), h35]
  have h37 : (b0_g_37 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_37; rw [gpr_set_ne hr (by omega), h36]
  have h38 : (b0_g_38 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_38; rw [gpr_set_ne hr (by omega), h37]
  have h39 : (b0_g_39 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_39; rw [gpr_set_ne hr (by omega), h38]
  have h40 : (b0_g_40 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_40; rw [gpr_set_ne hr (by omega), h39]
  have h41 : (b0_g_41 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_41; rw [gpr_set_ne hr (by change r ≠ 13; omega), h40]
  have h42 : (b0_g_42 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_42; rw [gpr_set_ne hr (by omega), h41]
  have h43 : (b0_g_43 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_43; rw [gpr_set_ne hr (by omega), h42]
  have h44 : (b0_g_44 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_44; rw [gpr_set_ne hr (by omega), h43]
  have h45 : (b0_g_45 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_45; rw [gpr_set_ne hr (by omega), h44]
  have h46 : (b0_g_46 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_46; rw [gpr_set_ne hr (by change r ≠ 13; omega), h45]
  have h47 : (b0_g_47 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_47; rw [gpr_set_ne hr (by omega), h46]
  have h48 : (b0_g_48 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_48; rw [gpr_set_ne hr (by omega), h47]
  have h49 : (b0_g_49 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_49; rw [gpr_set_ne hr (by change r ≠ 8; omega), h48]
  have h50 : (b0_g_50 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_50; rw [gpr_set_ne hr (by change r ≠ 10; omega), h49]
  have h52 : (b0_g_52 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_52; rw [gpr_set_ne hr (by change r ≠ 8; omega), h50]
  have h53 : (b0_g_53 base g sp fl V lo0 hi0 lo2 hi2 lo4 hi4 lo9 hi9)[r]'hr = g[r]'hr := by
    unfold b0_g_53; rw [gpr_set_ne hr (by change r ≠ 9; omega), h52]
  exact ⟨h2, h4, h9, h50, h53⟩

private theorem eval_phase1 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    let g31 := b0_g_31 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3
    g31[8] = t0 a b ∧ g31[10] = t1 a b ∧ g31[9] = t2 a b ∧ g31[11] = t3 a b ∧
    g31[15] = scC0 ∧ g31[14] = scC1 + 1#64 := by
  have h1_8  : (b0_g_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8]  = b.d0 := by rw [b0_g_1, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
  have h1_11 : (b0_g_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d1 := by rw [b0_g_1, gpr_set_eq (by decide)]
  have h2_15 : (b0_g_2 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = 0x000000000000BEBF#64 := by
    rw [b0_g_2]; exact (gpr_set_eq (by decide)).trans ((movzG_eq _ 0#2 48831#16 15#5).trans (by decide +kernel))
  have h3_8  : (b0_g_3 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8]  = b.d0 := by rw [b0_g_3, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_2, gpr_set_ne (by decide) (by decide), h1_8]
  have h3_9  : (b0_g_3 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9]  = a.d0 := by rw [b0_g_3, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
  have h3_10 : (b0_g_3 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = a.d1 := by rw [b0_g_3, gpr_set_eq (by decide)]
  have h3_11 : (b0_g_3 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d1 := by rw [b0_g_3, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_2, gpr_set_ne (by decide) (by decide), h1_11]
  have h3_15 : (b0_g_3 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = 0x000000000000BEBF#64 := by rw [b0_g_3, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h2_15]
  have h4_15 : (b0_g_4 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = 0x000000002FC9BEBF#64 := by
    rw [b0_g_4]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 1#2 12233#16 15#5 (by decide) _ h3_15).trans (by decide +kernel))
  have h5_12 : (b0_g_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := by rw [b0_g_5, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
  have h5_14 : (b0_g_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = b.d3 := by rw [b0_g_5, gpr_set_eq (by decide)]
  have h6_16 : (b0_g_6 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = 0x0000000000005FC4#64 := by
    rw [b0_g_6]; exact (gpr_set_eq (by decide)).trans ((movzG_eq _ 0#2 24516#16 16#5).trans (by decide +kernel))
  have h6_15 : (b0_g_6 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = 0x000000002FC9BEBF#64 := by
    rw [b0_g_6, gpr_set_ne (by decide) (by decide), b0_g_5, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h4_15]
  have h7_15 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = 0x0000A1732FC9BEBF#64 := by
    rw [b0_g_7]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 2#2 41331#16 15#5 (by decide) _ h6_15).trans (by decide +kernel))
  have h7_16 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = 0x0000000000005FC4#64 := by rw [b0_g_7, gpr_set_ne (by decide) (by decide), h6_16]
  have h8_16 : (b0_g_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = 0x0000000050B75FC4#64 := by
    rw [b0_g_8]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 1#2 20663#16 16#5 (by decide) _ h7_16).trans (by decide +kernel))
  have h8_8  : (b0_g_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8]  = b.d0 := by rw [b0_g_8, gpr_set_ne (by decide) (by decide), b0_g_7, gpr_set_ne (by decide) (by decide), b0_g_6, gpr_set_ne (by decide) (by decide), b0_g_5, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_4, gpr_set_ne (by decide) (by decide), h3_8]
  have h8_9  : (b0_g_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9]  = a.d0 := by rw [b0_g_8, gpr_set_ne (by decide) (by decide), b0_g_7, gpr_set_ne (by decide) (by decide), b0_g_6, gpr_set_ne (by decide) (by decide), b0_g_5, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_4, gpr_set_ne (by decide) (by decide), h3_9]
  have h9_8  : (b0_g_9 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8]  = s0 a b := by
    rw [b0_g_9]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 8#5 9#5 8#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h8_8, h8_9]; rfl
  have h9_c  : Sail.BitVec.extractLsb (b0_fl_9 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = c0 a b := by
    rw [b0_fl_9]; refine (addsShiftG_val_c _ 8#5 9#5 8#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h8_8, h8_9]; rfl
  have h10_9  : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9]  = a.d2 := by rw [b0_g_10, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
  have h10_13 : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = a.d3 := by rw [b0_g_10, gpr_set_eq (by decide)]
  have h10_10 : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = a.d1 := by rw [b0_g_10, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_9, gpr_set_ne (by decide) (by decide), b0_g_8, gpr_set_ne (by decide) (by decide), b0_g_7, gpr_set_ne (by decide) (by decide), b0_g_6, gpr_set_ne (by decide) (by decide), b0_g_5, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_4, gpr_set_ne (by decide) (by decide), h3_10]
  have h10_11 : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d1 := by rw [b0_g_10, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_9, gpr_set_ne (by decide) (by decide), b0_g_8, gpr_set_ne (by decide) (by decide), b0_g_7, gpr_set_ne (by decide) (by decide), b0_g_6, gpr_set_ne (by decide) (by decide), b0_g_5, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_4, gpr_set_ne (by decide) (by decide), h3_11]
  have h11_10 : (b0_g_11 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = s1 a b := by
    rw [b0_g_11]; refine (gpr_set_eq (by decide)).trans ((adcsG_val_c _ _ 11#5 10#5 10#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h10_11, h10_10, h9_c]; rfl
  have h11_c  : Sail.BitVec.extractLsb (b0_fl_11 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = c1 a b := by
    rw [b0_fl_11]; refine (adcsG_val_c _ _ 11#5 10#5 10#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h10_11, h10_10, h9_c]; rfl
  have h11_15 : (b0_g_11 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = 0x0000A1732FC9BEBF#64 := by rw [b0_g_11, gpr_set_ne (by decide) (by decide), b0_g_10, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_9, gpr_set_ne (by decide) (by decide), b0_g_8, gpr_set_ne (by decide) (by decide), h7_15]
  have h12_15 : (b0_g_12 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = scC0 := by
    rw [b0_g_12]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 3#2 16429#16 15#5 (by decide) _ h11_15).trans (by decide +kernel))
  have h12_16 : (b0_g_12 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = 0x0000000050B75FC4#64 := by rw [b0_g_12, gpr_set_ne (by decide) (by decide), b0_g_11, gpr_set_ne (by decide) (by decide), b0_g_10, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_9, gpr_set_ne (by decide) (by decide), h8_16]
  have h13_16 : (b0_g_13 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = 0x0000231950B75FC4#64 := by
    rw [b0_g_13]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 2#2 8985#16 16#5 (by decide) _ h12_16).trans (by decide +kernel))
  have h14_16 : (b0_g_14 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = scC1 := by
    rw [b0_g_14]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 3#2 17745#16 16#5 (by decide) _ h13_16).trans (by decide +kernel))
  have h14_9  : (b0_g_14 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9]  = a.d2 := by rw [b0_g_14, gpr_set_ne (by decide) (by decide), b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide), b0_g_11, gpr_set_ne (by decide) (by decide), h10_9]
  have h14_12 : (b0_g_14 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := by rw [b0_g_14, gpr_set_ne (by decide) (by decide), b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide), b0_g_11, gpr_set_ne (by decide) (by decide), b0_g_10, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_9, gpr_set_ne (by decide) (by decide), b0_g_8, gpr_set_ne (by decide) (by decide), b0_g_7, gpr_set_ne (by decide) (by decide), b0_g_6, gpr_set_ne (by decide) (by decide), h5_12]
  have h15_9  : (b0_g_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9]  = s2 a b := by
    rw [b0_g_15]; refine (gpr_set_eq (by decide)).trans ((adcsG_val_c _ _ 12#5 9#5 9#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h14_12, h14_9, h11_c]; rfl
  have h15_c  : Sail.BitVec.extractLsb (b0_fl_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = c2 a b := by
    rw [b0_fl_15]; refine (adcsG_val_c _ _ 12#5 9#5 9#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h14_12, h14_9, h11_c]; rfl
  have h16_11 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = (if c2 a b = 1#1 then 1#64 else 0#64) := by
    rw [b0_g_16]; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 11#5).trans ?_); rw [h15_c]
  have h16_13 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = a.d3 := by rw [b0_g_16, gpr_set_ne (by decide) (by decide), b0_g_15, gpr_set_ne (by decide) (by decide), b0_g_14, gpr_set_ne (by decide) (by decide), b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide), b0_g_11, gpr_set_ne (by decide) (by decide), h10_13]
  have h16_14 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = b.d3 := by rw [b0_g_16, gpr_set_ne (by decide) (by decide), b0_g_15, gpr_set_ne (by decide) (by decide), b0_g_14, gpr_set_ne (by decide) (by decide), b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide), b0_g_11, gpr_set_ne (by decide) (by decide), b0_g_10, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_9, gpr_set_ne (by decide) (by decide), b0_g_8, gpr_set_ne (by decide) (by decide), b0_g_7, gpr_set_ne (by decide) (by decide), b0_g_6, gpr_set_ne (by decide) (by decide), h5_14]
  have h17_c  : Sail.BitVec.extractLsb (b0_fl_17 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = c3 a b := by
    rw [b0_fl_17]; refine (adcsG_val_c _ _ 14#5 13#5 31#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h16_14, h16_13, h15_c]; rfl
  have h17_13 : (b0_g_17 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = a.d3 := by rw [b0_g_17, gpr_set_ne (by decide) (by decide), h16_13]
  have h17_14 : (b0_g_17 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = b.d3 := by rw [b0_g_17, gpr_set_ne (by decide) (by decide), h16_14]
  have h18_13 : (b0_g_18 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = b.d3 + a.d3 := by
    rw [b0_g_18]; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 14#5 13#5 13#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h17_14, h17_13]
  have h19_12 : (b0_g_19 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = (if c3 a b = 1#1 then 1#64 else 0#64) := by
    rw [b0_g_19]; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 12#5).trans ?_); rw [h17_c]
  have h20_14 : (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = 0x0000000000005FC5#64 := by
    rw [b0_g_20]; exact (gpr_set_eq (by decide)).trans ((movzG_eq _ 0#2 24517#16 14#5).trans (by decide +kernel))
  have h20_12 : (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = (if c3 a b = 1#1 then 1#64 else 0#64) := by rw [b0_g_20, gpr_set_ne (by decide) (by decide), h19_12]
  have h21_12 : (b0_g_21 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = (if c3 a b = 1#1 then -1#64 else 0#64) := by
    rw [b0_g_21]; refine (gpr_set_eq (by decide)).trans ((subShiftG_xzr_val _ 12#5 12#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h20_12]
    rcases bit1 (c3 a b) with h | h <;> rw [h] <;> decide
  have h21_14 : (b0_g_21 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = 0x0000000000005FC5#64 := by rw [b0_g_21, gpr_set_ne (by decide) (by decide), h20_14]
  have h22_14 : (b0_g_22 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = 0x0000000050B75FC5#64 := by
    rw [b0_g_22]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 1#2 20663#16 14#5 (by decide) _ h21_14).trans (by decide +kernel))
  have h22_12 : (b0_g_22 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = (if c3 a b = 1#1 then -1#64 else 0#64) := by rw [b0_g_22, gpr_set_ne (by decide) (by decide), h21_12]
  have h22_15 : (b0_g_22 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = scC0 := by rw [b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide), b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide), b0_g_15, gpr_set_ne (by decide) (by decide), b0_g_14, gpr_set_ne (by decide) (by decide), b0_g_13, gpr_set_ne (by decide) (by decide), h12_15]
  have h23_17 : (b0_g_23 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[17] = mC0 a b := by
    rw [b0_g_23]; refine (gpr_set_eq (by decide)).trans ((andShiftG_val _ 12#5 15#5 17#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h22_12, h22_15]
    unfold mC0; rcases bit1 (c3 a b) with h | h <;> rw [h] <;> decide
  have h23_12 : (b0_g_23 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = (if c3 a b = 1#1 then -1#64 else 0#64) := by rw [b0_g_23, gpr_set_ne (by decide) (by decide), h22_12]
  have h23_16 : (b0_g_23 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = scC1 := by rw [b0_g_23, gpr_set_ne (by decide) (by decide), b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide), b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide), b0_g_15, gpr_set_ne (by decide) (by decide), h14_16]
  have h24_16 : (b0_g_24 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = mC1 a b := by
    rw [b0_g_24]; refine (gpr_set_eq (by decide)).trans ((andShiftG_val _ 12#5 16#5 16#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h23_12, h23_16]
    unfold mC1; rcases bit1 (c3 a b) with h | h <;> rw [h] <;> decide
  have h24_12 : (b0_g_24 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = (if c3 a b = 1#1 then -1#64 else 0#64) := by rw [b0_g_24, gpr_set_ne (by decide) (by decide), h23_12]
  have h25_12 : (b0_g_25 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = mC2 a b := by
    rw [b0_g_25]; refine (gpr_set_eq (by decide)).trans ((andImm1G_val _ 12#5 12#5 (by decide) _).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h24_12]
    unfold mC2; rcases bit1 (c3 a b) with h | h <;> rw [h] <;> decide
  have h25_8  : (b0_g_25 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8]  = s0 a b := by rw [b0_g_25, gpr_set_ne (by decide) (by decide), b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide), b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide), b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide), b0_g_15, gpr_set_ne (by decide) (by decide), b0_g_14, gpr_set_ne (by decide) (by decide), b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide), b0_g_11, gpr_set_ne (by decide) (by decide), b0_g_10, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h9_8]
  have h25_17 : (b0_g_25 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[17] = mC0 a b := by rw [b0_g_25, gpr_set_ne (by decide) (by decide), b0_g_24, gpr_set_ne (by decide) (by decide), h23_17]
  have h26_8  : (b0_g_26 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8]  = t0 a b := by
    rw [b0_g_26]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 17#5 8#5 8#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h25_17, h25_8]; rfl
  have h26_c  : Sail.BitVec.extractLsb (b0_fl_26 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = k0 a b := by
    rw [b0_fl_26]; refine (addsShiftG_val_c _ 17#5 8#5 8#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h25_17, h25_8]; rfl
  have h26_14 : (b0_g_26 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = 0x0000000050B75FC5#64 := by rw [b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide), b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide), h22_14]
  have h27_14 : (b0_g_27 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = 0x0000231950B75FC5#64 := by
    rw [b0_g_27]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 2#2 8985#16 14#5 (by decide) _ h26_14).trans (by decide +kernel))
  have h27_10 : (b0_g_27 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = s1 a b := by rw [b0_g_27, gpr_set_ne (by decide) (by decide), b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide), b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide), b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide), b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide), b0_g_15, gpr_set_ne (by decide) (by decide), b0_g_14, gpr_set_ne (by decide) (by decide), b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide), h11_10]
  have h27_16 : (b0_g_27 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = mC1 a b := by rw [b0_g_27, gpr_set_ne (by decide) (by decide), b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide), h24_16]
  have h28_10 : (b0_g_28 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = t1 a b := by
    rw [b0_g_28]; refine (gpr_set_eq (by decide)).trans ((adcsG_val_c _ _ 10#5 16#5 10#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h27_10, h27_16, h26_c]; rfl
  have h28_c  : Sail.BitVec.extractLsb (b0_fl_28 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = k1 a b := by
    rw [b0_fl_28]; refine (adcsG_val_c _ _ 10#5 16#5 10#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h27_10, h27_16, h26_c]; rfl
  have h28_14 : (b0_g_28 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = 0x0000231950B75FC5#64 := by rw [b0_g_28, gpr_set_ne (by decide) (by decide), h27_14]
  have h29_14 : (b0_g_29 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = scC1 + 1#64 := by
    rw [b0_g_29]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 3#2 17745#16 14#5 (by decide) _ h28_14).trans (by decide +kernel))
  have h29_9  : (b0_g_29 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9]  = s2 a b := by rw [b0_g_29, gpr_set_ne (by decide) (by decide), b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide), b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide), b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide), b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide), b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide), h15_9]
  have h29_12 : (b0_g_29 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = mC2 a b := by rw [b0_g_29, gpr_set_ne (by decide) (by decide), b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide), b0_g_26, gpr_set_ne (by decide) (by decide), h25_12]
  have h30_9  : (b0_g_30 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9]  = t2 a b := by
    rw [b0_g_30]; refine (gpr_set_eq (by decide)).trans ((adcsG_val_c _ _ 9#5 12#5 9#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h29_9, h29_12, h28_c]; rfl
  have h30_c  : Sail.BitVec.extractLsb (b0_fl_30 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = k2 a b := by
    rw [b0_fl_30]; refine (adcsG_val_c _ _ 9#5 12#5 9#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h29_9, h29_12, h28_c]; rfl
  have h30_11 : (b0_g_30 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = (if c2 a b = 1#1 then 1#64 else 0#64) := by rw [b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide), b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide), b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide), b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide), b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide), b0_g_17, gpr_set_ne (by decide) (by decide), h16_11]
  have h30_13 : (b0_g_30 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = b.d3 + a.d3 := by rw [b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide), b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide), b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide), b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide), b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide), h18_13]
  have h31_11 : (b0_g_31 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = t3 a b := by
    rw [b0_g_31]; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 13#5 11#5 11#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h30_13, h30_11, h30_c]; rfl
  refine ⟨?_, ?_, ?_, h31_11, ?_, ?_⟩
  · rw [b0_g_31, gpr_set_ne (by decide) (by decide), b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide), b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide), h26_8]
  · rw [b0_g_31, gpr_set_ne (by decide) (by decide), b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide), h28_10]
  · rw [b0_g_31, gpr_set_ne (by decide) (by decide), h30_9]
  · rw [b0_g_31, gpr_set_ne (by decide) (by decide), b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide), b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide), b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide), b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide), h22_15]
  · rw [b0_g_31, gpr_set_ne (by decide) (by decide), b0_g_30, gpr_set_ne (by decide) (by decide), h29_14]

private theorem eval_phase2 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    let g50 := b0_g_50 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3
    let g53 := b0_g_53 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3
    let res := csRes (tLimbs a b)
    g50[8] = res.d0 ∧ g50[10] = res.d1 ∧ g53[8] = res.d2 ∧ g53[9] = res.d3 := by
  obtain ⟨h31_8, h31_10, h31_9, h31_11, h31_15, h31_14⟩ := eval_phase1 base g sp fl V a b
  let t := tLimbs a b
  have h32_12 : (b0_g_32 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = csU0 t := by
    rw [b0_g_32]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 8#5 15#5 12#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h31_8, h31_15]; rfl
  have h32_c : Sail.BitVec.extractLsb (b0_fl_32 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = (if csB0 t then 1#1 else 0#1) := by
    rw [b0_fl_32]; refine (addsShiftG_val_c _ 8#5 15#5 12#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h31_8, h31_15]; simp [addCarry64, csB0, t, tLimbs]
  have h33_13 : (b0_g_33 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = carryFlag (csB0 t) := by
    rw [b0_g_33]; refine (gpr_set_eq (by decide)).trans ((sbcG_xzr_xzr _ _ 13#5).trans ?_); rw [h32_c]; cases csB0 t <;> decide
  have h34_13 : (b0_g_34 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = carryFlag (csB0 t) := by
    rw [b0_g_34]; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 13#5 13#5 (by decide) _ (csB0 t) h33_13)
  have h34_10 : (b0_g_34 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = t.d1 := by rw [b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), b0_g_32, gpr_set_ne (by decide) (by decide), h31_10]; rfl
  have h35_15 : (b0_g_35 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = t.d1 + carryFlag (csB0 t) := by
    rw [b0_g_35]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 13#5 10#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h34_13, h34_10, BitVec.add_comm]
  have h35_c : Sail.BitVec.extractLsb (b0_fl_35 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = addCarry64 t.d1 (carryFlag (csB0 t)) := by
    rw [b0_fl_35]; refine (addsShiftG_val_c _ 13#5 10#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h34_13, h34_10]; unfold addCarry64; simp only [Nat.add_comm]
  have h35_13 : (b0_g_35 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = carryFlag (csB0 t) := by rw [b0_g_35, gpr_set_ne (by decide) (by decide), h34_13]
  have h36_13 : (b0_g_36 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = (if addCarry64 t.d1 (carryFlag (csB0 t)) = 1#1 then carryFlag (csB0 t) + 1#64 else carryFlag (csB0 t)) := by
    rw [b0_g_36]; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 13#5 13#5 (by decide)).trans ?_); rw [h35_c]; simp only [BitVec.toNat_ofNat]; rw [h35_13]
  have h36_15 : (b0_g_36 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = t.d1 + carryFlag (csB0 t) := by rw [b0_g_36, gpr_set_ne (by decide) (by decide), h35_15]
  have h36_14 : (b0_g_36 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = scC1 + 1#64 := by rw [b0_g_36, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), b0_g_32, gpr_set_ne (by decide) (by decide), h31_14]
  have h37_14 : (b0_g_37 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = csU1 t := by
    rw [b0_g_37]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 15#5 14#5 14#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h36_15, h36_14]; rfl
  have h37_c : Sail.BitVec.extractLsb (b0_fl_37 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = addCarry64 (t.d1 + carryFlag (csB0 t)) (scC1 + 1#64) := by
    rw [b0_fl_37]; refine (addsShiftG_val_c _ 15#5 14#5 14#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h36_15, h36_14]
  have h37_13 : (b0_g_37 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = (if addCarry64 t.d1 (carryFlag (csB0 t)) = 1#1 then carryFlag (csB0 t) + 1#64 else carryFlag (csB0 t)) := by rw [b0_g_37, gpr_set_ne (by decide) (by decide), h36_13]
  have h38_13 : (b0_g_38 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = carryFlag (csB1 t) := by
    rw [b0_g_38]; refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 13#5 13#5 (by decide)).trans ?_); rw [h37_c]; simp only [BitVec.toNat_ofNat]; rw [h37_13]
    exact carryPropStep t.d1 scC1 (by decide +kernel) (csB0 t)
  have h39_13 : (b0_g_39 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = carryFlag (csB1 t) := by
    rw [b0_g_39]; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 13#5 13#5 (by decide) _ (csB1 t) h38_13)
  have h39_9 : (b0_g_39 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = t.d2 := by rw [b0_g_39, gpr_set_ne (by decide) (by decide), b0_g_38, gpr_set_ne (by decide) (by decide), b0_g_37, gpr_set_ne (by decide) (by decide), b0_g_36, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), b0_g_32, gpr_set_ne (by decide) (by decide), h31_9]; rfl
  have h40_15 : (b0_g_40 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = t.d2 + carryFlag (csB1 t) := by
    rw [b0_g_40]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 9#5 13#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h39_9, h39_13]
  have h40_c : Sail.BitVec.extractLsb (b0_fl_40 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = addCarry64 t.d2 (carryFlag (csB1 t)) := by
    rw [b0_fl_40]; refine (addsShiftG_val_c _ 9#5 13#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h39_9, h39_13]
  have h40_13 : (b0_g_40 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = carryFlag (csB1 t) := by rw [b0_g_40, gpr_set_ne (by decide) (by decide), h39_13]
  have h41_13 : (b0_g_41 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = (if addCarry64 t.d2 (carryFlag (csB1 t)) = 1#1 then carryFlag (csB1 t) + 1#64 else carryFlag (csB1 t)) := by
    rw [b0_g_41]; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 13#5 13#5 (by decide)).trans ?_); rw [h40_c]; simp only [BitVec.toNat_ofNat]; rw [h40_13]
  have h41_15 : (b0_g_41 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = t.d2 + carryFlag (csB1 t) := by rw [b0_g_41, gpr_set_ne (by decide) (by decide), h40_15]
  have h42_15 : (b0_g_42 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = csU2 t := by
    rw [b0_g_42]; refine (gpr_set_eq (by decide)).trans ((addsImmG_val_c _ _ _ _ 15#5 15#5 2#12 (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h41_15]; rfl
  have h42_c : Sail.BitVec.extractLsb (b0_fl_42 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = addCarry64 (t.d2 + carryFlag (csB1 t)) (scC2 + 1#64) := by
    rw [b0_fl_42]; refine (addsImmG_val_c _ _ _ _ 15#5 15#5 2#12 (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h41_15]; rfl
  have h42_13 : (b0_g_42 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = (if addCarry64 t.d2 (carryFlag (csB1 t)) = 1#1 then carryFlag (csB1 t) + 1#64 else carryFlag (csB1 t)) := by rw [b0_g_42, gpr_set_ne (by decide) (by decide), h41_13]
  have h43_13 : (b0_g_43 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = carryFlag (csB2 t) := by
    rw [b0_g_43]; refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 13#5 13#5 (by decide)).trans ?_); rw [h42_c]; simp only [BitVec.toNat_ofNat]; rw [h42_13]
    exact carryPropStep t.d2 scC2 (by decide +kernel) (csB1 t)
  have h44_13 : (b0_g_44 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = carryFlag (csB2 t) := by
    rw [b0_g_44]; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 13#5 13#5 (by decide) _ (csB2 t) h43_13)
  have h44_11 : (b0_g_44 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = t.d3 := by rw [b0_g_44, gpr_set_ne (by decide) (by decide), b0_g_43, gpr_set_ne (by decide) (by decide), b0_g_42, gpr_set_ne (by decide) (by decide), b0_g_41, gpr_set_ne (by decide) (by decide), b0_g_40, gpr_set_ne (by decide) (by decide), b0_g_39, gpr_set_ne (by decide) (by decide), b0_g_38, gpr_set_ne (by decide) (by decide), b0_g_37, gpr_set_ne (by decide) (by decide), b0_g_36, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), b0_g_32, gpr_set_ne (by decide) (by decide), h31_11]; rfl
  have h45_16 : (b0_g_45 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = t.d3 + carryFlag (csB2 t) := by
    rw [b0_g_45]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 11#5 13#5 16#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h44_11, h44_13]
  have h45_c : Sail.BitVec.extractLsb (b0_fl_45 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = addCarry64 t.d3 (carryFlag (csB2 t)) := by
    rw [b0_fl_45]; refine (addsShiftG_val_c _ 11#5 13#5 16#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h44_11, h44_13]
  have h45_13 : (b0_g_45 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = carryFlag (csB2 t) := by rw [b0_g_45, gpr_set_ne (by decide) (by decide), h44_13]
  have h46_13 : (b0_g_46 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = (if addCarry64 t.d3 (carryFlag (csB2 t)) = 1#1 then carryFlag (csB2 t) + 1#64 else carryFlag (csB2 t)) := by
    rw [b0_g_46]; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 13#5 13#5 (by decide)).trans ?_); rw [h45_c]; simp only [BitVec.toNat_ofNat]; rw [h45_13]
  have h46_16 : (b0_g_46 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = t.d3 + carryFlag (csB2 t) := by rw [b0_g_46, gpr_set_ne (by decide) (by decide), h45_16]
  have h47_16 : (b0_g_47 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = csU3 t := by
    rw [b0_g_47]; refine (gpr_set_eq (by decide)).trans ((addsImmG_val_c _ _ _ _ 16#5 16#5 1#12 (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h46_16]; rfl
  have h47_c : Sail.BitVec.extractLsb (b0_fl_47 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = addCarry64 (t.d3 + carryFlag (csB2 t)) (0#64 + 1#64) := by
    rw [b0_fl_47]; refine (addsImmG_val_c _ _ _ _ 16#5 16#5 1#12 (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h46_16]; rfl
  have h47_13 : (b0_g_47 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = (if addCarry64 t.d3 (carryFlag (csB2 t)) = 1#1 then carryFlag (csB2 t) + 1#64 else carryFlag (csB2 t)) := by rw [b0_g_47, gpr_set_ne (by decide) (by decide), h46_13]
  have h48_n : Sail.BitVec.extractLsb (b0_fl_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 3 3 = (if csB3 t then 0#1 else 1#1) := by
    rw [b0_fl_48]
    have hv : (if Sail.BitVec.extractLsb (b0_fl_47 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 = 1#1
        then (b0_g_47 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[(13#5 : BitVec 5).toNat]
        else (b0_g_47 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[(13#5 : BitVec 5).toNat] - 1#64) = carryFlag (csB3 t) := by
      rw [h47_c]; simp only [BitVec.toNat_ofNat]; rw [h47_13]
      exact carryPropStep t.d3 0#64 (by decide +kernel) (csB2 t)
    exact (sbcsG_xn_xzr_n_flag _ _ 13#5 31#5 (by decide) (csB3 t) hv).2
  have h48_8  : (b0_g_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8]  = t.d0 := by rw [b0_g_48, gpr_set_ne (by decide) (by decide), b0_g_47, gpr_set_ne (by decide) (by decide), b0_g_46, gpr_set_ne (by decide) (by decide), b0_g_45, gpr_set_ne (by decide) (by decide), b0_g_44, gpr_set_ne (by decide) (by decide), b0_g_43, gpr_set_ne (by decide) (by decide), b0_g_42, gpr_set_ne (by decide) (by decide), b0_g_41, gpr_set_ne (by decide) (by decide), b0_g_40, gpr_set_ne (by decide) (by decide), b0_g_39, gpr_set_ne (by decide) (by decide), b0_g_38, gpr_set_ne (by decide) (by decide), b0_g_37, gpr_set_ne (by decide) (by decide), b0_g_36, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), b0_g_32, gpr_set_ne (by decide) (by decide), h31_8]; rfl
  have h48_12 : (b0_g_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = csU0 t := by rw [b0_g_48, gpr_set_ne (by decide) (by decide), b0_g_47, gpr_set_ne (by decide) (by decide), b0_g_46, gpr_set_ne (by decide) (by decide), b0_g_45, gpr_set_ne (by decide) (by decide), b0_g_44, gpr_set_ne (by decide) (by decide), b0_g_43, gpr_set_ne (by decide) (by decide), b0_g_42, gpr_set_ne (by decide) (by decide), b0_g_41, gpr_set_ne (by decide) (by decide), b0_g_40, gpr_set_ne (by decide) (by decide), b0_g_39, gpr_set_ne (by decide) (by decide), b0_g_38, gpr_set_ne (by decide) (by decide), b0_g_37, gpr_set_ne (by decide) (by decide), b0_g_36, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), h32_12]
  have h48_10 : (b0_g_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = t.d1 := by rw [b0_g_48, gpr_set_ne (by decide) (by decide), b0_g_47, gpr_set_ne (by decide) (by decide), b0_g_46, gpr_set_ne (by decide) (by decide), b0_g_45, gpr_set_ne (by decide) (by decide), b0_g_44, gpr_set_ne (by decide) (by decide), b0_g_43, gpr_set_ne (by decide) (by decide), b0_g_42, gpr_set_ne (by decide) (by decide), b0_g_41, gpr_set_ne (by decide) (by decide), b0_g_40, gpr_set_ne (by decide) (by decide), b0_g_39, gpr_set_ne (by decide) (by decide), b0_g_38, gpr_set_ne (by decide) (by decide), b0_g_37, gpr_set_ne (by decide) (by decide), b0_g_36, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide), h34_10]
  have h48_14 : (b0_g_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = csU1 t := by rw [b0_g_48, gpr_set_ne (by decide) (by decide), b0_g_47, gpr_set_ne (by decide) (by decide), b0_g_46, gpr_set_ne (by decide) (by decide), b0_g_45, gpr_set_ne (by decide) (by decide), b0_g_44, gpr_set_ne (by decide) (by decide), b0_g_43, gpr_set_ne (by decide) (by decide), b0_g_42, gpr_set_ne (by decide) (by decide), b0_g_41, gpr_set_ne (by decide) (by decide), b0_g_40, gpr_set_ne (by decide) (by decide), b0_g_39, gpr_set_ne (by decide) (by decide), b0_g_38, gpr_set_ne (by decide) (by decide), h37_14]
  have h48_9  : (b0_g_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9]  = t.d2 := by rw [b0_g_48, gpr_set_ne (by decide) (by decide), b0_g_47, gpr_set_ne (by decide) (by decide), b0_g_46, gpr_set_ne (by decide) (by decide), b0_g_45, gpr_set_ne (by decide) (by decide), b0_g_44, gpr_set_ne (by decide) (by decide), b0_g_43, gpr_set_ne (by decide) (by decide), b0_g_42, gpr_set_ne (by decide) (by decide), b0_g_41, gpr_set_ne (by decide) (by decide), b0_g_40, gpr_set_ne (by decide) (by decide), h39_9]
  have h48_15 : (b0_g_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = csU2 t := by rw [b0_g_48, gpr_set_ne (by decide) (by decide), b0_g_47, gpr_set_ne (by decide) (by decide), b0_g_46, gpr_set_ne (by decide) (by decide), b0_g_45, gpr_set_ne (by decide) (by decide), b0_g_44, gpr_set_ne (by decide) (by decide), b0_g_43, gpr_set_ne (by decide) (by decide), h42_15]
  have h48_11 : (b0_g_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = t.d3 := by rw [b0_g_48, gpr_set_ne (by decide) (by decide), b0_g_47, gpr_set_ne (by decide) (by decide), b0_g_46, gpr_set_ne (by decide) (by decide), b0_g_45, gpr_set_ne (by decide) (by decide), h44_11]
  have h48_16 : (b0_g_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = csU3 t := by rw [b0_g_48, gpr_set_ne (by decide) (by decide), h47_16]
  have h49_8 : (b0_g_49 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = (csRes t).d0 := by
    rw [b0_g_49]; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 8#5 12#5 8#5 (by decide) (by decide)).trans ?_); rw [h48_n]; simp only [BitVec.toNat_ofNat]; rw [h48_8, h48_12]; unfold csRes; cases csB3 t <;> simp
  have h50_8 : (b0_g_50 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = (csRes t).d0 := by rw [b0_g_50, gpr_set_ne (by decide) (by decide), h49_8]
  have h50_10 : (b0_g_50 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = (csRes t).d1 := by
    rw [b0_g_50]; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 10#5 14#5 10#5 (by decide) (by decide)).trans ?_); rw [h48_n]; simp only [BitVec.toNat_ofNat]
    have h49_10 : (b0_g_49 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = t.d1 := by rw [b0_g_49, gpr_set_ne (by decide) (by decide), h48_10]
    have h49_14 : (b0_g_49 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = csU1 t := by rw [b0_g_49, gpr_set_ne (by decide) (by decide), h48_14]
    rw [h49_10, h49_14]; unfold csRes; cases csB3 t <;> simp
  have h52_8 : (b0_g_52 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = (csRes t).d2 := by
    rw [b0_g_52]; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 9#5 15#5 8#5 (by decide) (by decide)).trans ?_); rw [h48_n]; simp only [BitVec.toNat_ofNat]
    have h50_9  : (b0_g_50 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9]  = t.d2 := by rw [b0_g_50, gpr_set_ne (by decide) (by decide), b0_g_49, gpr_set_ne (by decide) (by decide), h48_9]
    have h50_15 : (b0_g_50 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[15] = csU2 t := by rw [b0_g_50, gpr_set_ne (by decide) (by decide), b0_g_49, gpr_set_ne (by decide) (by decide), h48_15]
    rw [h50_9, h50_15]; unfold csRes; cases csB3 t <;> simp
  have h53_8 : (b0_g_53 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = (csRes t).d2 := by rw [b0_g_53, gpr_set_ne (by decide) (by decide), h52_8]
  have h53_9 : (b0_g_53 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = (csRes t).d3 := by
    rw [b0_g_53]; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 11#5 16#5 9#5 (by decide) (by decide)).trans ?_); rw [h48_n]; simp only [BitVec.toNat_ofNat]
    have h52_11 : (b0_g_52 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = t.d3 := by rw [b0_g_52, gpr_set_ne (by decide) (by decide), b0_g_50, gpr_set_ne (by decide) (by decide), b0_g_49, gpr_set_ne (by decide) (by decide), h48_11]
    have h52_16 : (b0_g_52 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[16] = csU3 t := by rw [b0_g_52, gpr_set_ne (by decide) (by decide), b0_g_50, gpr_set_ne (by decide) (by decide), b0_g_49, gpr_set_ne (by decide) (by decide), h48_16]
    rw [h52_11, h52_16]; unfold csRes; cases csB3 t <;> simp
  exact ⟨h50_8, h50_10, h53_8, h53_9⟩

/-! ## Main joined contract for `ct_sc_add` (aliasing-safe) -/

/-- Byte view after writing a `Limbs4` value at `[rPtr .. rPtr+31]`. -/
def patchLimbs4 (V : Bytes) (rPtr : BitVec 64) (v : Limbs4) : Bytes :=
  patch (patch V rPtr 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE v.d0 v.d1).extractLsb' (8 * j) 8))
    (rPtr + 16#64) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE v.d2 v.d3).extractLsb' (8 * j) 8)

theorem ct_sc_add_contract (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base : BitVec 64) (hCode : Gen.CtScAddBlocks.CodeAt E base)
    (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes)
    (rPtr aPtr bPtr : BitVec 64) (a b : Limbs4) (ha : a.val < scN) (hb : b.val < scN)
    (hx0 : g[0] = rPtr) (hx1 : g[1] = aPtr) (hx2 : g[2] = bPtr)
    (hReadALo : ReadOK s₀ V aPtr 16 (pair16 a.d0 a.d1))
    (hReadAHi : ReadOK s₀ V (aPtr + 16#64) 16 (pair16 a.d2 a.d3))
    (hReadBLo : ReadOK s₀ V bPtr 16 (pair16 b.d0 b.d1))
    (hReadBHi : ReadOK s₀ V (bPtr + 16#64) 16 (pair16 b.d2 b.d3))
    (hWrRLo : WriteNormalOK E s₀ rPtr 16) (hAlRLo : Mem.Store.isAligned rPtr 8 = true)
    (hWrRHi : WriteNormalOK E s₀ (rPtr + 16#64) 16) (hAlRHi : Mem.Store.isAligned (rPtr + 16#64) 8 = true) :
    ∃ g' fl',
      (∀ r (hr : r < 31), 19 ≤ r → g'[r]'hr = g[r]'hr) ∧
      Contract E (pcAt base 0) (pcAt base 54)
        (atState s₀ g sp fl V)
        (atState s₀ g' sp fl' (patchLimbs4 V rPtr (scAdd a b))) := by
  have hu0 := g_untouched base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 0 (by decide) (Or.inl (by decide))
  have hu1 := g_untouched base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 1 (by decide) (Or.inl (by decide))
  have hu2 := g_untouched base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 2 (by decide) (Or.inl (by decide))
  have hOff0  : LoadStore.LdpOffset.offset ⟨1, 0, 11, 2, 8⟩ = 0#64 := by decide
  have hOff2  : LoadStore.LdpOffset.offset ⟨1, 0, 10, 1, 9⟩ = 0#64 := by decide
  have hOff4  : LoadStore.LdpOffset.offset ⟨1, 2, 14, 2, 12⟩ = 16#64 := by decide
  have hOff9  : LoadStore.LdpOffset.offset ⟨1, 2, 13, 1, 9⟩ = 16#64 := by decide
  have hOff50 : LoadStore.StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = 0#64 := by decide
  have hOff53 : LoadStore.StpOffset.offset ⟨1, 2, 9, 0, 8⟩ = 16#64 := by decide
  have hOk : Block0Ok E s₀ base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [baseOf_gpr g sp 2#5 (by decide), hOff0]; simp only [BitVec.toNat_ofNat, BitVec.add_zero, hx2]; exact hReadBLo
    · rw [baseOf_gpr _ sp 1#5 (by decide), hOff2]; simp only [BitVec.toNat_ofNat, BitVec.add_zero, hu1.1, hx1]; exact hReadALo
    · rw [baseOf_gpr _ sp 2#5 (by decide), hOff4]; simp only [BitVec.toNat_ofNat, hu2.2.1, hx2]; exact hReadBHi
    · rw [baseOf_gpr _ sp 1#5 (by decide), hOff9]; simp only [BitVec.toNat_ofNat, hu1.2.2.1, hx1]; exact hReadAHi
    · rw [baseOf_gpr _ sp 0#5 (by decide), hOff50]; simp only [BitVec.toNat_ofNat, BitVec.add_zero, hu0.2.2.2.1, hx0]; exact hWrRLo
    · rw [baseOf_gpr _ sp 0#5 (by decide), hOff50]; simp only [BitVec.toNat_ofNat, BitVec.add_zero, hu0.2.2.2.1, hx0]; exact hAlRLo
    · rw [baseOf_gpr _ sp 0#5 (by decide), hOff53]; simp only [BitVec.toNat_ofNat, hu0.2.2.2.2, hx0]; exact hWrRHi
    · rw [baseOf_gpr _ sp 0#5 (by decide), hOff53]; simp only [BitVec.toNat_ofNat, hu0.2.2.2.2, hx0]; exact hAlRHi
  have hblk := block0 E good det s₀ base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 hCode hOk
  obtain ⟨h50_8, h50_10, h53_8, h53_9⟩ := eval_phase2 base g sp fl V a b
  have hres := csRes_tLimbs_eq_scAdd ha hb
  rw [hres] at h50_8 h50_10 h53_8 h53_9
  have hV : b0_V_54 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 = patchLimbs4 V rPtr (scAdd a b) := by
    unfold b0_V_54 b0_V_51 patchLimbs4
    have ha50 : baseOf (b0_g_50 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) sp 0#5 +
        LoadStore.StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = rPtr := by
      rw [baseOf_gpr _ sp 0#5 (by decide), hOff50]; simp only [BitVec.toNat_ofNat, BitVec.add_zero, hu0.2.2.2.1, hx0]
    have ha53 : baseOf (b0_g_53 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) sp 0#5 +
        LoadStore.StpOffset.offset ⟨1, 2, 9, 0, 8⟩ = rPtr + 16#64 := by
      rw [baseOf_gpr _ sp 0#5 (by decide), hOff53]; simp only [BitVec.toNat_ofNat, hu0.2.2.2.2, hx0]
    have hd50_8  : IsaWitness.Forms.Impl.LdstKit.storeData 64 8#5  (onGpr (b0_g_50 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)) = (scAdd a b).d0 := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, onGpr, h50_8]
    have hd50_10 : IsaWitness.Forms.Impl.LdstKit.storeData 64 10#5 (onGpr (b0_g_50 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)) = (scAdd a b).d1 := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, onGpr, h50_10]
    have hd53_8  : IsaWitness.Forms.Impl.LdstKit.storeData 64 8#5  (onGpr (b0_g_53 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)) = (scAdd a b).d2 := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, onGpr, h53_8]
    have hd53_9  : IsaWitness.Forms.Impl.LdstKit.storeData 64 9#5  (onGpr (b0_g_53 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)) = (scAdd a b).d3 := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, onGpr, h53_9]
    rw [ha50, ha53, hd50_8, hd50_10, hd53_8, hd53_9]
  refine ⟨b0_g_53 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3,
          some (b0_fl_48 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3), ?_, ?_⟩
  · intro r hr h19
    exact (g_untouched base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 r hr (Or.inr (by omega))).2.2.2.2
  · rw [← hV]; exact hblk

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScAdd
end
