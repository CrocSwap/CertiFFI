/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScFromBytesBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval

/-!
# Joined Contract for `ct_sc_from_bytes` (D2915 Phase 2 — 7/11, 41 words)

Joins the D2936 generated basic-block contract `Gen.CtScFromBytesBlocks.block0`
(instructions `0 .. 39`, straight-line) directly to the pure specification
`scFromBytes` in `Scalar.Math`, reusing `CondSubN` and `SnapEval`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScFromBytes

open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScFromBytes
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScFromBytesBlocks
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open SvebM1b

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-! ## Byte-order helper: `le64` and `rev` (`Reversal.Byte.swap .X64`) -/

/-- Pack 8 bytes in little-endian order into a 64-bit word. -/
def le64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  BitVec.ofNat 64
    (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
     b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56)

theorem le64_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (le64 b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
  unfold le64
  rw [BitVec.toNat_ofNat]
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem getLsbD_writeLane (src dst : BitVec 64) (lo hi i : Nat) (hi64 : i < 64) :
    (Reversal.Byte.writeLane src (lo, hi) dst).getLsbD i =
      if hi ≤ i ∧ i < hi + 8 then src.getLsbD (lo + (i - hi)) else dst.getLsbD i := by
  unfold Reversal.Byte.writeLane Sail.BitVec.updateSubrange'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_extractLsb', hi64, decide_true, Bool.true_and]
  by_cases h1 : hi ≤ i <;> by_cases h2 : i < hi + 8
  · have hlt : ¬ i < hi := by omega
    have hlt8 : i - hi < 8 := by omega
    have hlt64 : i - hi < 64 := by omega
    simp [h1, h2, hlt, hlt8, hlt64]
  · have hlt : ¬ i < hi := by omega
    have hlt8 : ¬ (i - hi < 8) := by omega
    simp [h1, h2, hlt, hlt8]
  · have hlt : i < hi := by omega
    simp [h1, h2, hlt]
  · have hlt : i < hi := by omega
    simp [h1, h2, hlt]

private theorem getLsbD_swap_X64 (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (Reversal.Byte.swap .X64 x).getLsbD i =
      if i < 8 then x.getLsbD (56 + i)
      else if i < 16 then x.getLsbD (48 + (i - 8))
      else if i < 24 then x.getLsbD (40 + (i - 16))
      else if i < 32 then x.getLsbD (32 + (i - 24))
      else if i < 40 then x.getLsbD (24 + (i - 32))
      else if i < 48 then x.getLsbD (16 + (i - 40))
      else if i < 56 then x.getLsbD (8 + (i - 48))
      else x.getLsbD (i - 56) := by
  unfold Reversal.Byte.swap Reversal.Byte.foldSwap Reversal.Byte.lanes
    Reversal.Byte.Shape.width Reversal.Byte.Shape.bytes
  simp only [List.range, List.range.loop, List.map, List.foldl]
  rw [getLsbD_writeLane _ _ 56 0 i hi, getLsbD_writeLane _ _ 48 8 i hi,
      getLsbD_writeLane _ _ 40 16 i hi, getLsbD_writeLane _ _ 32 24 i hi,
      getLsbD_writeLane _ _ 24 32 i hi, getLsbD_writeLane _ _ 16 40 i hi,
      getLsbD_writeLane _ _ 8 48 i hi, getLsbD_writeLane _ _ 0 56 i hi]
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · have ha : 8 ≤ i := by omega
      simp [h0, h1, ha]
    · by_cases h2 : i < 24
      · have ha : 16 ≤ i := by omega
        simp [h0, h1, h2, ha]
      · by_cases h3 : i < 32
        · have ha : 24 ≤ i := by omega
          simp [h0, h1, h2, h3, ha]
        · by_cases h4 : i < 40
          · have ha : 32 ≤ i := by omega
            simp [h0, h1, h2, h3, h4, ha]
          · by_cases h5 : i < 48
            · have ha : 40 ≤ i := by omega
              simp [h0, h1, h2, h3, h4, h5, ha]
            · by_cases h6 : i < 56
              · have ha : 48 ≤ i := by omega
                simp [h0, h1, h2, h3, h4, h5, h6, ha]
              · have ha : 56 ≤ i := by omega
                simp [h0, h1, h2, h3, h4, h5, h6, ha, hi]

private theorem testBit_add_mul_pow8 (a : BitVec 8) (m k : Nat) :
    (a.toNat + m * 2 ^ 8).testBit k = if k < 8 then a.getLsbD k else m.testBit (k - 8) := by
  have ha := a.isLt
  rw [BitVec.getLsbD]
  by_cases hk : k < 8
  · simp only [hk, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hpow : 2 ^ 8 = 2 ^ k * 2 ^ (8 - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a.toNat + m * 2 ^ 8) / 2 ^ k = a.toNat / 2 ^ k + m * 2 ^ (8 - k) := by
      rw [hpow, show m * (2 ^ k * 2 ^ (8 - k)) = 2 ^ k * (m * 2 ^ (8 - k)) from by
        rw [Nat.mul_left_comm]]
      exact Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)
    rw [hdiv]
    have heven : 2 ^ (8 - k) = 2 * 2 ^ (7 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [heven, show m * (2 * 2 ^ (7 - k)) = (m * 2 ^ (7 - k)) * 2 from by
      rw [Nat.mul_comm 2, ← Nat.mul_assoc]]
    rw [Nat.add_mul_mod_self_right]
  · simp only [hk, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ 8 * 2 ^ (k - 8) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem getLsbD_le64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (i : Nat) (hi : i < 64) :
    (le64 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD i =
      if i < 8 then b0.getLsbD i
      else if i < 16 then b1.getLsbD (i - 8)
      else if i < 24 then b2.getLsbD (i - 16)
      else if i < 32 then b3.getLsbD (i - 24)
      else if i < 40 then b4.getLsbD (i - 32)
      else if i < 48 then b5.getLsbD (i - 40)
      else if i < 56 then b6.getLsbD (i - 48)
      else b7.getLsbD (i - 56) := by
  have hnest : b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 =
      b0.toNat + (b1.toNat + (b2.toNat + (b3.toNat + (b4.toNat + (b5.toNat +
        (b6.toNat + b7.toNat * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8 := by omega
  unfold le64
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, hnest]
  rw [testBit_add_mul_pow8]
  by_cases h0 : i < 8
  · simp [h0]
  · simp only [h0, ↓reduceIte]; rw [testBit_add_mul_pow8]
    by_cases h1 : i < 16
    · have : i - 8 < 8 := by omega
      simp [h1, this]
    · have h1' : ¬ (i - 8 < 8) := by omega
      simp only [h1, h1', ↓reduceIte]; rw [testBit_add_mul_pow8]
      by_cases h2 : i < 24
      · have : i - 16 < 8 := by omega
        simp [h2, this, Nat.sub_sub]
      · have h2' : ¬ (i - 8 - 8 < 8) := by omega
        simp only [h2, h2', ↓reduceIte]; rw [testBit_add_mul_pow8]
        by_cases h3 : i < 32
        · have : i - 24 < 8 := by omega
          simp [h3, this, Nat.sub_sub]
        · have h3' : ¬ (i - 8 - 8 - 8 < 8) := by omega
          simp only [h3, h3', ↓reduceIte]; rw [testBit_add_mul_pow8]
          by_cases h4 : i < 40
          · have : i - 32 < 8 := by omega
            simp [h4, this, Nat.sub_sub]
          · have h4' : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
            simp only [h4, h4', ↓reduceIte]; rw [testBit_add_mul_pow8]
            by_cases h5 : i < 48
            · have : i - 40 < 8 := by omega
              simp [h5, this, Nat.sub_sub]
            · have h5' : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
              simp only [h5, h5', ↓reduceIte]; rw [testBit_add_mul_pow8]
              by_cases h6 : i < 56
              · have : i - 48 < 8 := by omega
                simp [h6, this, Nat.sub_sub]
              · have h6' : ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                simp only [h6, h6', ↓reduceIte, show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i - 56 by omega]
                rfl

private theorem swap_X64_le64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Reversal.Byte.swap .X64 (le64 b0 b1 b2 b3 b4 b5 b6 b7) =
      be64 b0 b1 b2 b3 b4 b5 b6 b7 := by
  have hbe : be64 b0 b1 b2 b3 b4 b5 b6 b7 = le64 b7 b6 b5 b4 b3 b2 b1 b0 := by
    unfold be64 le64; congr 1; omega
  rw [hbe]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := hi
  rw [getLsbD_swap_X64 _ i hi, getLsbD_le64 _ _ _ _ _ _ _ _ i hi]
  by_cases h0 : i < 8
  · simp only [h0, ↓reduceIte]; rw [getLsbD_le64 _ _ _ _ _ _ _ _ _ (by omega)]; simp [show ¬(56 + i < 8) by omega, show ¬(56 + i < 16) by omega, show ¬(56 + i < 24) by omega, show ¬(56 + i < 32) by omega, show ¬(56 + i < 40) by omega, show ¬(56 + i < 48) by omega, show ¬(56 + i < 56) by omega]
  · by_cases h1 : i < 16
    · simp only [h0, h1, ↓reduceIte]; rw [getLsbD_le64 _ _ _ _ _ _ _ _ _ (by omega)]; simp [show ¬(48 + (i - 8) < 8) by omega, show ¬(48 + (i - 8) < 16) by omega, show ¬(48 + (i - 8) < 24) by omega, show ¬(48 + (i - 8) < 32) by omega, show ¬(48 + (i - 8) < 40) by omega, show ¬(48 + (i - 8) < 48) by omega, show 48 + (i - 8) < 56 by omega]
    · by_cases h2 : i < 24
      · simp only [h0, h1, h2, ↓reduceIte]; rw [getLsbD_le64 _ _ _ _ _ _ _ _ _ (by omega)]; simp [show ¬(40 + (i - 16) < 8) by omega, show ¬(40 + (i - 16) < 16) by omega, show ¬(40 + (i - 16) < 24) by omega, show ¬(40 + (i - 16) < 32) by omega, show ¬(40 + (i - 16) < 40) by omega, show 40 + (i - 16) < 48 by omega]
      · by_cases h3 : i < 32
        · simp only [h0, h1, h2, h3, ↓reduceIte]; rw [getLsbD_le64 _ _ _ _ _ _ _ _ _ (by omega)]; simp [show ¬(32 + (i - 24) < 8) by omega, show ¬(32 + (i - 24) < 16) by omega, show ¬(32 + (i - 24) < 24) by omega, show ¬(32 + (i - 24) < 32) by omega, show 32 + (i - 24) < 40 by omega]
        · by_cases h4 : i < 40
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]; rw [getLsbD_le64 _ _ _ _ _ _ _ _ _ (by omega)]; simp [show ¬(24 + (i - 32) < 8) by omega, show ¬(24 + (i - 32) < 16) by omega, show ¬(24 + (i - 32) < 24) by omega, show 24 + (i - 32) < 32 by omega]
          · by_cases h5 : i < 48
            · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; rw [getLsbD_le64 _ _ _ _ _ _ _ _ _ (by omega)]; simp [show ¬(16 + (i - 40) < 8) by omega, show ¬(16 + (i - 40) < 16) by omega, show 16 + (i - 40) < 24 by omega]
            · by_cases h6 : i < 56
              · simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; rw [getLsbD_le64 _ _ _ _ _ _ _ _ _ (by omega)]; simp [show ¬(8 + (i - 48) < 8) by omega, show 8 + (i - 48) < 16 by omega]
              · simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; rw [getLsbD_le64 _ _ _ _ _ _ _ _ (i - 56) (by omega)]; simp [show i - 56 < 8 by omega]

/-! ## Untouched-register preservation for `block0` -/

private theorem g_untouched (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (lo_1 hi_1 lo_18 hi_18 : BitVec 64)
    (r : Nat) (hr : r < 31) (hnd : r = 1 ∨ 19 ≤ r) :
    (b0_g_1 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr ∧
    (b0_g_18 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr ∧
    (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr ∧
    (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by
  have h1  : (b0_g_1  base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_1,  gpr_set_ne hr (by omega)]
  have h2  : (b0_g_2  base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_2,  gpr_set_ne hr (by omega), gpr_set_ne hr (by omega), h1]
  have h3  : (b0_g_3  base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_3,  gpr_set_ne hr (by omega), h2]
  have h4  : (b0_g_4  base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_4,  gpr_set_ne hr (by omega), h3]
  have h5  : (b0_g_5  base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_5,  gpr_set_ne hr (by change r ≠ 8; omega), h4]
  have h6  : (b0_g_6  base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_6,  gpr_set_ne hr (by omega), h5]
  have h7  : (b0_g_7  base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_7,  gpr_set_ne hr (by omega), h6]
  have h8  : (b0_g_8  base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_8,  gpr_set_ne hr (by omega), h7]
  have h9  : (b0_g_9  base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_9,  gpr_set_ne hr (by omega), h8]
  have h10 : (b0_g_10 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_10, gpr_set_ne hr (by omega), h9]
  have h11 : (b0_g_11 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_11, gpr_set_ne hr (by omega), h10]
  have h12 : (b0_g_12 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_12, gpr_set_ne hr (by omega), h11]
  have h13 : (b0_g_13 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_13, gpr_set_ne hr (by omega), h12]
  have h14 : (b0_g_14 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_14, gpr_set_ne hr (by omega), h13]
  have h15 : (b0_g_15 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_15, gpr_set_ne hr (by omega), h14]
  have h16 : (b0_g_16 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_16, gpr_set_ne hr (by omega), h15]
  have h17 : (b0_g_17 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_17, gpr_set_ne hr (by change r ≠ 12; omega), h16]
  have h18 : (b0_g_18 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_18, gpr_set_ne hr (by omega), h17]
  have h19 : (b0_g_19 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_19, gpr_set_ne hr (by omega), gpr_set_ne hr (by omega), h18]
  have h20 : (b0_g_20 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_20, gpr_set_ne hr (by omega), h19]
  have h21 : (b0_g_21 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_21, gpr_set_ne hr (by omega), h20]
  have h22 : (b0_g_22 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_22, gpr_set_ne hr (by omega), h21]
  have h23 : (b0_g_23 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_23, gpr_set_ne hr (by omega), h22]
  have h24 : (b0_g_24 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_24, gpr_set_ne hr (by omega), h23]
  have h25 : (b0_g_25 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_25, gpr_set_ne hr (by change r ≠ 12; omega), h24]
  have h26 : (b0_g_26 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_26, gpr_set_ne hr (by omega), h25]
  have h27 : (b0_g_27 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_27, gpr_set_ne hr (by omega), h26]
  have h28 : (b0_g_28 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_28, gpr_set_ne hr (by omega), h27]
  have h29 : (b0_g_29 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_29, gpr_set_ne hr (by omega), h28]
  have h30 : (b0_g_30 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_30, gpr_set_ne hr (by change r ≠ 12; omega), h29]
  have h31 : (b0_g_31 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_31, gpr_set_ne hr (by omega), h30]
  have h32 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_32, gpr_set_ne hr (by omega), h31]
  have h33 : (b0_g_33 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_33, gpr_set_ne hr (by change r ≠ 9; omega), h32]
  have h34 : (b0_g_34 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_34, gpr_set_ne hr (by omega), h33]
  have h35 : (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_35, gpr_set_ne hr (by change r ≠ 11; omega), h34]
  have h37 : (b0_g_37 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_37, gpr_set_ne hr (by change r ≠ 9; omega), h35]
  have h38 : (b0_g_38 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_38, gpr_set_ne hr (by change r ≠ 11; omega), h37]
  have h39 : (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18)[r]'hr = g[r]'hr := by rw [b0_g_39, gpr_set_ne hr (by omega), h38]
  exact ⟨h1, h18, h35, h39⟩

private theorem g0_and_g8 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (lo_1 hi_1 lo_18 hi_18 : BitVec 64) :
    (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)[0] = g[0] ∧
    (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18)[8] = g[0] := by
  have h4_0 : (b0_g_4 base g sp fl V lo_1 hi_1 lo_18 hi_18)[0] = g[0] := by
    rw [b0_g_4, gpr_set_ne (by decide) (by decide), b0_g_3, gpr_set_ne (by decide) (by decide),
      b0_g_2, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide),
      b0_g_1, gpr_set_ne (by decide) (by decide)]
  have h5_8 : (b0_g_5 base g sp fl V lo_1 hi_1 lo_18 hi_18)[8] = g[0] := by
    rw [b0_g_5]
    refine (gpr_set_eq (by decide)).trans ((orrMovG_val _ 0#5 8#5 (by decide)).trans ?_)
    simp only [BitVec.toNat_ofNat]; exact h4_0
  have h35_0 : (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)[0] = g[0] := by
    rw [b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide),
      b0_g_33, gpr_set_ne (by decide) (by decide), b0_g_32, gpr_set_ne (by decide) (by decide),
      b0_g_31, gpr_set_ne (by decide) (by decide), b0_g_30, gpr_set_ne (by decide) (by decide),
      b0_g_29, gpr_set_ne (by decide) (by decide), b0_g_28, gpr_set_ne (by decide) (by decide),
      b0_g_27, gpr_set_ne (by decide) (by decide), b0_g_26, gpr_set_ne (by decide) (by decide),
      b0_g_25, gpr_set_ne (by decide) (by decide), b0_g_24, gpr_set_ne (by decide) (by decide),
      b0_g_23, gpr_set_ne (by decide) (by decide), b0_g_22, gpr_set_ne (by decide) (by decide),
      b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide),
      b0_g_19, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide),
      b0_g_18, gpr_set_ne (by decide) (by decide), b0_g_17, gpr_set_ne (by decide) (by decide),
      b0_g_16, gpr_set_ne (by decide) (by decide), b0_g_15, gpr_set_ne (by decide) (by decide),
      b0_g_14, gpr_set_ne (by decide) (by decide), b0_g_13, gpr_set_ne (by decide) (by decide),
      b0_g_12, gpr_set_ne (by decide) (by decide), b0_g_11, gpr_set_ne (by decide) (by decide),
      b0_g_10, gpr_set_ne (by decide) (by decide), b0_g_9, gpr_set_ne (by decide) (by decide),
      b0_g_8, gpr_set_ne (by decide) (by decide), b0_g_7, gpr_set_ne (by decide) (by decide),
      b0_g_6, gpr_set_ne (by decide) (by decide), b0_g_5, gpr_set_ne (by decide) (by decide), h4_0]
  have h39_8 : (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18)[8] = g[0] := by
    rw [b0_g_39, gpr_set_ne (by decide) (by decide), b0_g_38, gpr_set_ne (by decide) (by decide),
      b0_g_37, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide),
      b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide),
      b0_g_32, gpr_set_ne (by decide) (by decide), b0_g_31, gpr_set_ne (by decide) (by decide),
      b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide),
      b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide),
      b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide),
      b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide),
      b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide),
      b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide),
      gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide),
      b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide),
      b0_g_15, gpr_set_ne (by decide) (by decide), b0_g_14, gpr_set_ne (by decide) (by decide),
      b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide),
      b0_g_11, gpr_set_ne (by decide) (by decide), b0_g_10, gpr_set_ne (by decide) (by decide),
      b0_g_9, gpr_set_ne (by decide) (by decide), b0_g_8, gpr_set_ne (by decide) (by decide),
      b0_g_7, gpr_set_ne (by decide) (by decide), b0_g_6, gpr_set_ne (by decide) (by decide), h5_8]
  exact ⟨h35_0, h39_8⟩

/-! ## Pure symbolic evaluation of `b0_g_1 .. b0_g_39` -/

private theorem eval_all (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (lo_1 hi_1 lo_18 hi_18 : BitVec 64) :
    let t : Limbs4 := ⟨Reversal.Byte.swap .X64 hi_1, Reversal.Byte.swap .X64 lo_1,
                       Reversal.Byte.swap .X64 hi_18, Reversal.Byte.swap .X64 lo_18⟩
    let res := csRes t
    let g35 := b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18
    let g39 := b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18
    g35[9] = res.d0 ∧ g35[11] = res.d1 ∧ g39[9] = res.d2 ∧ g39[11] = res.d3 ∧
    g39[0] = (if csB3 t then 1#64 else 0#64) := by
  let t : Limbs4 := ⟨Reversal.Byte.swap .X64 hi_1, Reversal.Byte.swap .X64 lo_1,
                     Reversal.Byte.swap .X64 hi_18, Reversal.Byte.swap .X64 lo_18⟩
  have h1_9 : (b0_g_1 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = 0x000000000000BEBF#64 := by
    rw [b0_g_1]; exact (gpr_set_eq (by decide)).trans ((movzG_eq _ 0#2 48831#16 9#5).trans (by decide +kernel))
  have h2_11 : (b0_g_2 base g sp fl V lo_1 hi_1 lo_18 hi_18)[11] = lo_1 := by
    rw [b0_g_2, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
  have h2_10 : (b0_g_2 base g sp fl V lo_1 hi_1 lo_18 hi_18)[10] = hi_1 := by
    rw [b0_g_2, gpr_set_eq (by decide)]
  have h2_9 : (b0_g_2 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = 0x000000000000BEBF#64 := by
    rw [b0_g_2, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h1_9]
  have h3_9 : (b0_g_3 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = 0x000000002FC9BEBF#64 := by
    rw [b0_g_3]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 1#2 12233#16 9#5 (by decide) _ h2_9).trans (by decide +kernel))
  have h4_13 : (b0_g_4 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = 0x0000000000005FC5#64 := by
    rw [b0_g_4]; exact (gpr_set_eq (by decide)).trans ((movzG_eq _ 0#2 24517#16 13#5).trans (by decide +kernel))
  have h5_9 : (b0_g_5 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = 0x000000002FC9BEBF#64 := by
    rw [b0_g_5, gpr_set_ne (by decide) (by decide), b0_g_4, gpr_set_ne (by decide) (by decide), h3_9]
  have h6_9 : (b0_g_6 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = 0x0000A1732FC9BEBF#64 := by
    rw [b0_g_6]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 2#2 41331#16 9#5 (by decide) _ h5_9).trans (by decide +kernel))
  have h6_13 : (b0_g_6 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = 0x0000000000005FC5#64 := by
    rw [b0_g_6, gpr_set_ne (by decide) (by decide), b0_g_5, gpr_set_ne (by decide) (by decide), h4_13]
  have h7_13 : (b0_g_7 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = 0x0000000050B75FC5#64 := by
    rw [b0_g_7]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 1#2 20663#16 13#5 (by decide) _ h6_13).trans (by decide +kernel))
  have h7_9 : (b0_g_7 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = 0x0000A1732FC9BEBF#64 := by
    rw [b0_g_7, gpr_set_ne (by decide) (by decide), h6_9]
  have h8_9 : (b0_g_8 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = scC0 := by
    rw [b0_g_8]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 3#2 16429#16 9#5 (by decide) _ h7_9).trans (by decide +kernel))
  have h8_10 : (b0_g_8 base g sp fl V lo_1 hi_1 lo_18 hi_18)[10] = hi_1 := by
    rw [b0_g_8, gpr_set_ne (by decide) (by decide), b0_g_7, gpr_set_ne (by decide) (by decide),
      b0_g_6, gpr_set_ne (by decide) (by decide), b0_g_5, gpr_set_ne (by decide) (by decide),
      b0_g_4, gpr_set_ne (by decide) (by decide), b0_g_3, gpr_set_ne (by decide) (by decide), h2_10]
  have h9_10 : (b0_g_9 base g sp fl V lo_1 hi_1 lo_18 hi_18)[10] = t.d0 := by
    rw [b0_g_9]; refine (gpr_set_eq (by decide)).trans ((rev64G_val _ 10#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h8_10]
  have h9_11 : (b0_g_9 base g sp fl V lo_1 hi_1 lo_18 hi_18)[11] = lo_1 := by
    rw [b0_g_9, gpr_set_ne (by decide) (by decide), b0_g_8, gpr_set_ne (by decide) (by decide),
      b0_g_7, gpr_set_ne (by decide) (by decide), b0_g_6, gpr_set_ne (by decide) (by decide),
      b0_g_5, gpr_set_ne (by decide) (by decide), b0_g_4, gpr_set_ne (by decide) (by decide),
      b0_g_3, gpr_set_ne (by decide) (by decide), h2_11]
  have h10_11 : (b0_g_10 base g sp fl V lo_1 hi_1 lo_18 hi_18)[11] = t.d1 := by
    rw [b0_g_10]; refine (gpr_set_eq (by decide)).trans ((rev64G_val _ 11#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h9_11]
  have h10_10 : (b0_g_10 base g sp fl V lo_1 hi_1 lo_18 hi_18)[10] = t.d0 := by
    rw [b0_g_10, gpr_set_ne (by decide) (by decide), h9_10]
  have h10_9 : (b0_g_10 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = scC0 := by
    rw [b0_g_10, gpr_set_ne (by decide) (by decide), b0_g_9, gpr_set_ne (by decide) (by decide), h8_9]
  have h11_9 : (b0_g_11 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = csU0 t := by
    rw [b0_g_11]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 10#5 9#5 9#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h10_10, h10_9]; rfl
  have h11_c : Sail.BitVec.extractLsb (b0_fl_11 base g sp fl V lo_1 hi_1 lo_18 hi_18) 1 1 = (if csB0 t then 1#1 else 0#1) := by
    rw [b0_fl_11]; refine (addsShiftG_val_c _ 10#5 9#5 9#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h10_10, h10_9]; simp [addCarry64, csB0]
  have h11_13 : (b0_g_11 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = 0x0000000050B75FC5#64 := by
    rw [b0_g_11, gpr_set_ne (by decide) (by decide), b0_g_10, gpr_set_ne (by decide) (by decide),
      b0_g_9, gpr_set_ne (by decide) (by decide), b0_g_8, gpr_set_ne (by decide) (by decide), h7_13]
  have h12_13 : (b0_g_12 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = 0x0000231950B75FC5#64 := by
    rw [b0_g_12]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 2#2 8985#16 13#5 (by decide) _ h11_13).trans (by decide +kernel))
  have h13_12 : (b0_g_13 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB0 t) := by
    rw [b0_g_13]; refine (gpr_set_eq (by decide)).trans ((sbcG_xzr_xzr _ _ 12#5).trans ?_); rw [h11_c]; cases csB0 t <;> decide
  have h13_13 : (b0_g_13 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = 0x0000231950B75FC5#64 := by
    rw [b0_g_13, gpr_set_ne (by decide) (by decide), h12_13]
  have h14_13 : (b0_g_14 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = scC1 + 1#64 := by
    rw [b0_g_14]; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 3#2 17745#16 13#5 (by decide) _ h13_13).trans (by decide +kernel))
  have h14_12 : (b0_g_14 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB0 t) := by
    rw [b0_g_14, gpr_set_ne (by decide) (by decide), h13_12]
  have h15_12 : (b0_g_15 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB0 t) := by
    rw [b0_g_15]; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 12#5 12#5 (by decide) _ (csB0 t) h14_12)
  have h15_11 : (b0_g_15 base g sp fl V lo_1 hi_1 lo_18 hi_18)[11] = t.d1 := by
    rw [b0_g_15, gpr_set_ne (by decide) (by decide), b0_g_14, gpr_set_ne (by decide) (by decide),
      b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide),
      b0_g_11, gpr_set_ne (by decide) (by decide), h10_11]
  have h16_14 : (b0_g_16 base g sp fl V lo_1 hi_1 lo_18 hi_18)[14] = t.d1 + carryFlag (csB0 t) := by
    rw [b0_g_16]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 11#5 12#5 14#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h15_11, h15_12]
  have h16_c : Sail.BitVec.extractLsb (b0_fl_16 base g sp fl V lo_1 hi_1 lo_18 hi_18) 1 1 = addCarry64 t.d1 (carryFlag (csB0 t)) := by
    rw [b0_fl_16]; refine (addsShiftG_val_c _ 11#5 12#5 14#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h15_11, h15_12]
  have h16_12 : (b0_g_16 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB0 t) := by
    rw [b0_g_16, gpr_set_ne (by decide) (by decide), h15_12]
  have h17_12 : (b0_g_17 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = (if addCarry64 t.d1 (carryFlag (csB0 t)) = 1#1 then carryFlag (csB0 t) + 1#64 else carryFlag (csB0 t)) := by
    rw [b0_g_17]; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 12#5 12#5 (by decide)).trans ?_); rw [h16_c]; simp only [BitVec.toNat_ofNat]; rw [h16_12]
  have h17_14 : (b0_g_17 base g sp fl V lo_1 hi_1 lo_18 hi_18)[14] = t.d1 + carryFlag (csB0 t) := by
    rw [b0_g_17, gpr_set_ne (by decide) (by decide), h16_14]
  have h17_13 : (b0_g_17 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = scC1 + 1#64 := by
    rw [b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide),
      b0_g_15, gpr_set_ne (by decide) (by decide), h14_13]
  have h18_13 : (b0_g_18 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = csU1 t := by
    rw [b0_g_18]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 14#5 13#5 13#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h17_14, h17_13]; rfl
  have h18_c : Sail.BitVec.extractLsb (b0_fl_18 base g sp fl V lo_1 hi_1 lo_18 hi_18) 1 1 = addCarry64 (t.d1 + carryFlag (csB0 t)) (scC1 + 1#64) := by
    rw [b0_fl_18]; refine (addsShiftG_val_c _ 14#5 13#5 13#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h17_14, h17_13]
  have h19_16 : (b0_g_19 base g sp fl V lo_1 hi_1 lo_18 hi_18)[16] = lo_18 := by
    rw [b0_g_19, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
  have h19_14 : (b0_g_19 base g sp fl V lo_1 hi_1 lo_18 hi_18)[14] = hi_18 := by
    rw [b0_g_19, gpr_set_eq (by decide)]
  have h19_12 : (b0_g_19 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = (if addCarry64 t.d1 (carryFlag (csB0 t)) = 1#1 then carryFlag (csB0 t) + 1#64 else carryFlag (csB0 t)) := by
    rw [b0_g_19, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide), h17_12]
  have h20_12 : (b0_g_20 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB1 t) := by
    rw [b0_g_20]; refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 12#5 12#5 (by decide)).trans ?_); rw [h18_c]; simp only [BitVec.toNat_ofNat]; rw [h19_12]
    exact carryPropStep t.d1 scC1 (by decide +kernel) (csB0 t)
  have h21_12 : (b0_g_21 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB1 t) := by
    rw [b0_g_21]; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 12#5 12#5 (by decide) _ (csB1 t) h20_12)
  have h21_14 : (b0_g_21 base g sp fl V lo_1 hi_1 lo_18 hi_18)[14] = hi_18 := by
    rw [b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide), h19_14]
  have h22_14 : (b0_g_22 base g sp fl V lo_1 hi_1 lo_18 hi_18)[14] = t.d2 := by
    rw [b0_g_22]; refine (gpr_set_eq (by decide)).trans ((rev64G_val _ 14#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h21_14]
  have h22_16 : (b0_g_22 base g sp fl V lo_1 hi_1 lo_18 hi_18)[16] = lo_18 := by
    rw [b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide), b0_g_20, gpr_set_ne (by decide) (by decide), h19_16]
  have h23_16 : (b0_g_23 base g sp fl V lo_1 hi_1 lo_18 hi_18)[16] = t.d3 := by
    rw [b0_g_23]; refine (gpr_set_eq (by decide)).trans ((rev64G_val _ 16#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h22_16]
  have h23_14 : (b0_g_23 base g sp fl V lo_1 hi_1 lo_18 hi_18)[14] = t.d2 := by
    rw [b0_g_23, gpr_set_ne (by decide) (by decide), h22_14]
  have h23_12 : (b0_g_23 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB1 t) := by
    rw [b0_g_23, gpr_set_ne (by decide) (by decide), b0_g_22, gpr_set_ne (by decide) (by decide), h21_12]
  have h24_15 : (b0_g_24 base g sp fl V lo_1 hi_1 lo_18 hi_18)[15] = t.d2 + carryFlag (csB1 t) := by
    rw [b0_g_24]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 14#5 12#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h23_14, h23_12]
  have h24_c : Sail.BitVec.extractLsb (b0_fl_24 base g sp fl V lo_1 hi_1 lo_18 hi_18) 1 1 = addCarry64 t.d2 (carryFlag (csB1 t)) := by
    rw [b0_fl_24]; refine (addsShiftG_val_c _ 14#5 12#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h23_14, h23_12]
  have h24_12 : (b0_g_24 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB1 t) := by
    rw [b0_g_24, gpr_set_ne (by decide) (by decide), h23_12]
  have h25_12 : (b0_g_25 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = (if addCarry64 t.d2 (carryFlag (csB1 t)) = 1#1 then carryFlag (csB1 t) + 1#64 else carryFlag (csB1 t)) := by
    rw [b0_g_25]; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 12#5 12#5 (by decide)).trans ?_); rw [h24_c]; simp only [BitVec.toNat_ofNat]; rw [h24_12]
  have h25_15 : (b0_g_25 base g sp fl V lo_1 hi_1 lo_18 hi_18)[15] = t.d2 + carryFlag (csB1 t) := by
    rw [b0_g_25, gpr_set_ne (by decide) (by decide), h24_15]
  have h26_15 : (b0_g_26 base g sp fl V lo_1 hi_1 lo_18 hi_18)[15] = csU2 t := by
    rw [b0_g_26]; refine (gpr_set_eq (by decide)).trans ((addsImmG_val_c _ _ _ _ 15#5 15#5 2#12 (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h25_15]; rfl
  have h26_c : Sail.BitVec.extractLsb (b0_fl_26 base g sp fl V lo_1 hi_1 lo_18 hi_18) 1 1 = addCarry64 (t.d2 + carryFlag (csB1 t)) (scC2 + 1#64) := by
    rw [b0_fl_26]; refine (addsImmG_val_c _ _ _ _ 15#5 15#5 2#12 (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h25_15]; rfl
  have h26_12 : (b0_g_26 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = (if addCarry64 t.d2 (carryFlag (csB1 t)) = 1#1 then carryFlag (csB1 t) + 1#64 else carryFlag (csB1 t)) := by
    rw [b0_g_26, gpr_set_ne (by decide) (by decide), h25_12]
  have h27_12 : (b0_g_27 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB2 t) := by
    rw [b0_g_27]; refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 12#5 12#5 (by decide)).trans ?_); rw [h26_c]; simp only [BitVec.toNat_ofNat]; rw [h26_12]
    exact carryPropStep t.d2 scC2 (by decide +kernel) (csB1 t)
  have h28_12 : (b0_g_28 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB2 t) := by
    rw [b0_g_28]; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 12#5 12#5 (by decide) _ (csB2 t) h27_12)
  have h28_16 : (b0_g_28 base g sp fl V lo_1 hi_1 lo_18 hi_18)[16] = t.d3 := by
    rw [b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide),
      b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide),
      b0_g_24, gpr_set_ne (by decide) (by decide), h23_16]
  have h29_17 : (b0_g_29 base g sp fl V lo_1 hi_1 lo_18 hi_18)[17] = t.d3 + carryFlag (csB2 t) := by
    rw [b0_g_29]; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 16#5 12#5 17#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h28_16, h28_12]
  have h29_c : Sail.BitVec.extractLsb (b0_fl_29 base g sp fl V lo_1 hi_1 lo_18 hi_18) 1 1 = addCarry64 t.d3 (carryFlag (csB2 t)) := by
    rw [b0_fl_29]; refine (addsShiftG_val_c _ 16#5 12#5 17#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h28_16, h28_12]
  have h29_12 : (b0_g_29 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB2 t) := by
    rw [b0_g_29, gpr_set_ne (by decide) (by decide), h28_12]
  have h30_12 : (b0_g_30 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = (if addCarry64 t.d3 (carryFlag (csB2 t)) = 1#1 then carryFlag (csB2 t) + 1#64 else carryFlag (csB2 t)) := by
    rw [b0_g_30]; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 12#5 12#5 (by decide)).trans ?_); rw [h29_c]; simp only [BitVec.toNat_ofNat]; rw [h29_12]
  have h30_17 : (b0_g_30 base g sp fl V lo_1 hi_1 lo_18 hi_18)[17] = t.d3 + carryFlag (csB2 t) := by
    rw [b0_g_30, gpr_set_ne (by decide) (by decide), h29_17]
  have h31_17 : (b0_g_31 base g sp fl V lo_1 hi_1 lo_18 hi_18)[17] = csU3 t := by
    rw [b0_g_31]; refine (gpr_set_eq (by decide)).trans ((addsImmG_val_c _ _ _ _ 17#5 17#5 1#12 (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h30_17]; rfl
  have h31_c : Sail.BitVec.extractLsb (b0_fl_31 base g sp fl V lo_1 hi_1 lo_18 hi_18) 1 1 = addCarry64 (t.d3 + carryFlag (csB2 t)) (0#64 + 1#64) := by
    rw [b0_fl_31]; refine (addsImmG_val_c _ _ _ _ 17#5 17#5 1#12 (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h30_17]; rfl
  have h31_12 : (b0_g_31 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = (if addCarry64 t.d3 (carryFlag (csB2 t)) = 1#1 then carryFlag (csB2 t) + 1#64 else carryFlag (csB2 t)) := by
    rw [b0_g_31, gpr_set_ne (by decide) (by decide), h30_12]
  have h32_hv : (if Sail.BitVec.extractLsb (b0_fl_31 base g sp fl V lo_1 hi_1 lo_18 hi_18) 1 1 = 1#1
      then (b0_g_31 base g sp fl V lo_1 hi_1 lo_18 hi_18)[(12#5 : BitVec 5).toNat]
      else (b0_g_31 base g sp fl V lo_1 hi_1 lo_18 hi_18)[(12#5 : BitVec 5).toNat] - 1#64) = carryFlag (csB3 t) := by
    rw [h31_c]; simp only [BitVec.toNat_ofNat]; rw [h31_12]
    exact carryPropStep t.d3 0#64 (by decide +kernel) (csB2 t)
  have h32_12 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB3 t) := by
    rw [b0_g_32]; exact (gpr_set_eq (by decide)).trans (sbcsG_xn_xzr_n_flag _ _ 12#5 12#5 (by decide) (csB3 t) h32_hv).1
  have h32_n : Sail.BitVec.extractLsb (b0_fl_32 base g sp fl V lo_1 hi_1 lo_18 hi_18) 3 3 = (if csB3 t then 0#1 else 1#1) := by
    rw [b0_fl_32]; exact (sbcsG_xn_xzr_n_flag _ _ 12#5 12#5 (by decide) (csB3 t) h32_hv).2
  have h32_10 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[10] = t.d0 := by
    rw [b0_g_32, gpr_set_ne (by decide) (by decide), b0_g_31, gpr_set_ne (by decide) (by decide),
      b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide),
      b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide),
      b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide),
      b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide),
      b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide),
      b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide),
      gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide),
      b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide),
      b0_g_15, gpr_set_ne (by decide) (by decide), b0_g_14, gpr_set_ne (by decide) (by decide),
      b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide),
      b0_g_11, gpr_set_ne (by decide) (by decide), h10_10]
  have h32_9 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = csU0 t := by
    rw [b0_g_32, gpr_set_ne (by decide) (by decide), b0_g_31, gpr_set_ne (by decide) (by decide),
      b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide),
      b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide),
      b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide),
      b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide),
      b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide),
      b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide),
      gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide),
      b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide),
      b0_g_15, gpr_set_ne (by decide) (by decide), b0_g_14, gpr_set_ne (by decide) (by decide),
      b0_g_13, gpr_set_ne (by decide) (by decide), b0_g_12, gpr_set_ne (by decide) (by decide), h11_9]
  have h32_11 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[11] = t.d1 := by
    rw [b0_g_32, gpr_set_ne (by decide) (by decide), b0_g_31, gpr_set_ne (by decide) (by decide),
      b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide),
      b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide),
      b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide),
      b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide),
      b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide),
      b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide),
      gpr_set_ne (by decide) (by decide), b0_g_18, gpr_set_ne (by decide) (by decide),
      b0_g_17, gpr_set_ne (by decide) (by decide), b0_g_16, gpr_set_ne (by decide) (by decide), h15_11]
  have h32_13 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = csU1 t := by
    rw [b0_g_32, gpr_set_ne (by decide) (by decide), b0_g_31, gpr_set_ne (by decide) (by decide),
      b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide),
      b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide),
      b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide),
      b0_g_24, gpr_set_ne (by decide) (by decide), b0_g_23, gpr_set_ne (by decide) (by decide),
      b0_g_22, gpr_set_ne (by decide) (by decide), b0_g_21, gpr_set_ne (by decide) (by decide),
      b0_g_20, gpr_set_ne (by decide) (by decide), b0_g_19, gpr_set_ne (by decide) (by decide),
      gpr_set_ne (by decide) (by decide), h18_13]
  have h32_14 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[14] = t.d2 := by
    rw [b0_g_32, gpr_set_ne (by decide) (by decide), b0_g_31, gpr_set_ne (by decide) (by decide),
      b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide),
      b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide),
      b0_g_26, gpr_set_ne (by decide) (by decide), b0_g_25, gpr_set_ne (by decide) (by decide),
      b0_g_24, gpr_set_ne (by decide) (by decide), h23_14]
  have h32_15 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[15] = csU2 t := by
    rw [b0_g_32, gpr_set_ne (by decide) (by decide), b0_g_31, gpr_set_ne (by decide) (by decide),
      b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide),
      b0_g_28, gpr_set_ne (by decide) (by decide), b0_g_27, gpr_set_ne (by decide) (by decide), h26_15]
  have h32_16 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[16] = t.d3 := by
    rw [b0_g_32, gpr_set_ne (by decide) (by decide), b0_g_31, gpr_set_ne (by decide) (by decide),
      b0_g_30, gpr_set_ne (by decide) (by decide), b0_g_29, gpr_set_ne (by decide) (by decide), h28_16]
  have h32_17 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_18 hi_18)[17] = csU3 t := by
    rw [b0_g_32, gpr_set_ne (by decide) (by decide), h31_17]
  have h33_9 : (b0_g_33 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = (csRes t).d0 := by
    rw [b0_g_33]; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 10#5 9#5 9#5 (by decide) (by decide)).trans ?_); rw [h32_n]; simp only [BitVec.toNat_ofNat]; rw [h32_10, h32_9]; unfold csRes; cases csB3 t <;> simp
  have h33_12 : (b0_g_33 base g sp fl V lo_1 hi_1 lo_18 hi_18)[12] = carryFlag (csB3 t) := by
    rw [b0_g_33, gpr_set_ne (by decide) (by decide), h32_12]
  have h34_10 : (b0_g_34 base g sp fl V lo_1 hi_1 lo_18 hi_18)[10] = carryFlag (csB3 t) := by
    rw [b0_g_34]; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 12#5 10#5 (by decide) _ (csB3 t) h33_12)
  have h34_11 : (b0_g_34 base g sp fl V lo_1 hi_1 lo_18 hi_18)[11] = t.d1 := by
    rw [b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), h32_11]
  have h34_13 : (b0_g_34 base g sp fl V lo_1 hi_1 lo_18 hi_18)[13] = csU1 t := by
    rw [b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), h32_13]
  have h35_9 : (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = (csRes t).d0 := by
    rw [b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), h33_9]
  have h35_11 : (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)[11] = (csRes t).d1 := by
    rw [b0_g_35]; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 11#5 13#5 11#5 (by decide) (by decide)).trans ?_); rw [h32_n]; simp only [BitVec.toNat_ofNat]; rw [h34_11, h34_13]; unfold csRes; cases csB3 t <;> simp
  have h35_14 : (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)[14] = t.d2 := by
    rw [b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), h32_14]
  have h35_15 : (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)[15] = csU2 t := by
    rw [b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), h32_15]
  have h37_9 : (b0_g_37 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = (csRes t).d2 := by
    rw [b0_g_37]; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 14#5 15#5 9#5 (by decide) (by decide)).trans ?_); rw [h32_n]; simp only [BitVec.toNat_ofNat]; rw [h35_14, h35_15]; unfold csRes; cases csB3 t <;> simp
  have h37_16 : (b0_g_37 base g sp fl V lo_1 hi_1 lo_18 hi_18)[16] = t.d3 := by
    rw [b0_g_37, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), h32_16]
  have h37_17 : (b0_g_37 base g sp fl V lo_1 hi_1 lo_18 hi_18)[17] = csU3 t := by
    rw [b0_g_37, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide), b0_g_34, gpr_set_ne (by decide) (by decide), b0_g_33, gpr_set_ne (by decide) (by decide), h32_17]
  have h38_11 : (b0_g_38 base g sp fl V lo_1 hi_1 lo_18 hi_18)[11] = (csRes t).d3 := by
    rw [b0_g_38]; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 16#5 17#5 11#5 (by decide) (by decide)).trans ?_); rw [h32_n]; simp only [BitVec.toNat_ofNat]; rw [h37_16, h37_17]; unfold csRes; cases csB3 t <;> simp
  have h38_10 : (b0_g_38 base g sp fl V lo_1 hi_1 lo_18 hi_18)[10] = carryFlag (csB3 t) := by
    rw [b0_g_38, gpr_set_ne (by decide) (by decide), b0_g_37, gpr_set_ne (by decide) (by decide), b0_g_35, gpr_set_ne (by decide) (by decide), h34_10]
  have h39_9 : (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18)[9] = (csRes t).d2 := by
    rw [b0_g_39, gpr_set_ne (by decide) (by decide), b0_g_38, gpr_set_ne (by decide) (by decide), h37_9]
  have h39_11 : (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18)[11] = (csRes t).d3 := by
    rw [b0_g_39, gpr_set_ne (by decide) (by decide), h38_11]
  have h39_0 : (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18)[0] = (if csB3 t then 1#64 else 0#64) := by
    rw [b0_g_39]; refine (gpr_set_eq (by decide)).trans ((addsImmG_val_c _ _ _ _ 0#5 10#5 1#12 (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h38_10]
    unfold carryFlag; cases csB3 t <;> decide
  exact ⟨h35_9, h35_11, h39_9, h39_11, h39_0⟩

/-! ## Main joined contract for `ct_sc_from_bytes` -/

/-- Byte view after writing a `Limbs4` value at `[rPtr .. rPtr+31]`. -/
def patchLimbs4 (V : Bytes) (rPtr : BitVec 64) (v : Limbs4) : Bytes :=
  patch (patch V rPtr 16 (fun j => (KitStp.stpLE v.d0 v.d1).extractLsb' (8 * j) 8))
    (rPtr + 16#64) 16 (fun j => (KitStp.stpLE v.d2 v.d3).extractLsb' (8 * j) 8)

theorem ct_sc_from_bytes_contract (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base : BitVec 64) (hCode : Gen.CtScFromBytesBlocks.CodeAt E base)
    (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes)
    (rPtr inPtr : BitVec 64) (bs : Vector (BitVec 8) 32)
    (hx0 : g[0] = rPtr) (hx1 : g[1] = inPtr)
    (hReadLo : ReadOK s₀ V inPtr 16
      (pair16 (le64 bs[0] bs[1] bs[2] bs[3] bs[4] bs[5] bs[6] bs[7])
              (le64 bs[8] bs[9] bs[10] bs[11] bs[12] bs[13] bs[14] bs[15])))
    (hReadHi : ReadOK s₀ V (inPtr + 16#64) 16
      (pair16 (le64 bs[16] bs[17] bs[18] bs[19] bs[20] bs[21] bs[22] bs[23])
              (le64 bs[24] bs[25] bs[26] bs[27] bs[28] bs[29] bs[30] bs[31])))
    (hWrRLo : WriteNormalOK E s₀ rPtr 16) (hAlRLo : Mem.Store.isAligned rPtr 8 = true)
    (hWrRHi : WriteNormalOK E s₀ (rPtr + 16#64) 16) (hAlRHi : Mem.Store.isAligned (rPtr + 16#64) 8 = true) :
    ∃ g' fl',
      g'[0] = (scFromBytes bs).2 ∧
      (∀ r (hr : r < 31), 19 ≤ r → g'[r]'hr = g[r]'hr) ∧
      Contract E (pcAt base 0) (pcAt base 40)
        (atState s₀ g sp fl V)
        (atState s₀ g' sp fl' (patchLimbs4 V rPtr (scFromBytes bs).1)) := by
  let lo_18 := le64 bs[0] bs[1] bs[2] bs[3] bs[4] bs[5] bs[6] bs[7]
  let hi_18 := le64 bs[8] bs[9] bs[10] bs[11] bs[12] bs[13] bs[14] bs[15]
  let lo_1  := le64 bs[16] bs[17] bs[18] bs[19] bs[20] bs[21] bs[22] bs[23]
  let hi_1  := le64 bs[24] bs[25] bs[26] bs[27] bs[28] bs[29] bs[30] bs[31]
  have hu1 := g_untouched base g sp fl V lo_1 hi_1 lo_18 hi_18 1 (by decide) (Or.inl rfl)
  obtain ⟨hg35_0, hg39_8⟩ := g0_and_g8 base g sp fl V lo_1 hi_1 lo_18 hi_18
  have haddr_1 : baseOf (b0_g_1 base g sp fl V lo_1 hi_1 lo_18 hi_18) sp 1#5 +
      LoadStore.LdpOffset.offset (⟨1, 2, 10, 1, 11⟩) = inPtr + 16#64 := by
    rw [baseOf_gpr _ sp 1#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hu1.1, hx1]
    have hoff : LoadStore.LdpOffset.offset (⟨1, 2, 10, 1, 11⟩) = 16#64 := by decide +kernel
    rw [hoff]
  have haddr_18 : baseOf (b0_g_18 base g sp fl V lo_1 hi_1 lo_18 hi_18) sp 1#5 +
      LoadStore.LdpOffset.offset (⟨1, 0, 14, 1, 16⟩) = inPtr := by
    rw [baseOf_gpr _ sp 1#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hu1.2.1, hx1]
    have hoff : LoadStore.LdpOffset.offset (⟨1, 0, 14, 1, 16⟩) = 0#64 := by decide +kernel
    rw [hoff, BitVec.add_zero]
  have haddr_35 : baseOf (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18) sp 0#5 +
      LoadStore.StpOffset.offset (⟨1, 0, 11, 0, 9⟩) = rPtr := by
    rw [baseOf_gpr _ sp 0#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hg35_0, hx0]
    have hoff : LoadStore.StpOffset.offset (⟨1, 0, 11, 0, 9⟩) = 0#64 := by decide +kernel
    rw [hoff, BitVec.add_zero]
  have haddr_39 : baseOf (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18) sp 8#5 +
      LoadStore.StpOffset.offset (⟨1, 2, 11, 8, 9⟩) = rPtr + 16#64 := by
    rw [baseOf_gpr _ sp 8#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hg39_8, hx0]
    have hoff : LoadStore.StpOffset.offset (⟨1, 2, 11, 8, 9⟩) = 16#64 := by decide +kernel
    rw [hoff]
  have hOk : Block0Ok E s₀ base g sp fl V lo_1 hi_1 lo_18 hi_18 :=
    ⟨haddr_1.symm ▸ hReadHi, haddr_18.symm ▸ hReadLo,
     haddr_35.symm ▸ hWrRLo, haddr_35.symm ▸ hAlRLo,
     haddr_39.symm ▸ hWrRHi, haddr_39.symm ▸ hAlRHi⟩
  have hblk := block0 E good det s₀ base g sp fl V lo_1 hi_1 lo_18 hi_18 hCode hOk
  obtain ⟨h35_9, h35_11, h39_9, h39_11, h39_0⟩ := eval_all base g sp fl V lo_1 hi_1 lo_18 hi_18
  have ht_eq : (⟨Reversal.Byte.swap .X64 hi_1, Reversal.Byte.swap .X64 lo_1,
                 Reversal.Byte.swap .X64 hi_18, Reversal.Byte.swap .X64 lo_18⟩ : Limbs4) =
      scFromBytesRaw bs := by
    unfold scFromBytesRaw
    simp only [lo_1, hi_1, lo_18, hi_18, swap_X64_le64]
  have hres_eq : csRes (scFromBytesRaw bs) = (scFromBytes bs).1 := by
    rw [csRes_eq_scCondSubN]; rfl
  have hov_eq : (if csB3 (scFromBytesRaw bs) then 1#64 else 0#64) = (scFromBytes bs).2 := by
    have hsp := scFromBytes_spec bs
    rw [hsp.2.2, csB3_eq, ← scFromBytes_raw_toNat, ScLimbs.toNat_eq_val]
    by_cases h : scN ≤ (scFromBytesRaw bs).val <;> simp [h]
  have hV : b0_V_40 base g sp fl V lo_1 hi_1 lo_18 hi_18 =
      patchLimbs4 V rPtr (scFromBytes bs).1 := by
    unfold b0_V_40 b0_V_36 patchLimbs4
    rw [haddr_35, haddr_39]
    have hsd : ∀ (g' : Vector (BitVec 64) 31) (r : BitVec 5) (lr : r.toNat < 31),
        IsaWitness.Forms.Impl.LdstKit.storeData 64 r (KitL1.onGpr g') = g'[r.toNat]'lr := by
      intro g' r lr
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, KitL1.onGpr, Nat.ne_of_lt lr, lr]
    have hs35_9 : IsaWitness.Forms.Impl.LdstKit.storeData 64 9#5 (KitL1.onGpr (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)) =
        (scFromBytes bs).1.d0 := by
      rw [hsd _ 9#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [h35_9, ht_eq, hres_eq]
    have hs35_11 : IsaWitness.Forms.Impl.LdstKit.storeData 64 11#5 (KitL1.onGpr (b0_g_35 base g sp fl V lo_1 hi_1 lo_18 hi_18)) =
        (scFromBytes bs).1.d1 := by
      rw [hsd _ 11#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [h35_11, ht_eq, hres_eq]
    have hs39_9 : IsaWitness.Forms.Impl.LdstKit.storeData 64 9#5 (KitL1.onGpr (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18)) =
        (scFromBytes bs).1.d2 := by
      rw [hsd _ 9#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [h39_9, ht_eq, hres_eq]
    have hs39_11 : IsaWitness.Forms.Impl.LdstKit.storeData 64 11#5 (KitL1.onGpr (b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18)) =
        (scFromBytes bs).1.d3 := by
      rw [hsd _ 11#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [h39_11, ht_eq, hres_eq]
    simp only [hs35_9, hs35_11, hs39_9, hs39_11]
  refine ⟨b0_g_39 base g sp fl V lo_1 hi_1 lo_18 hi_18,
          some (b0_fl_32 base g sp fl V lo_1 hi_1 lo_18 hi_18),
          ?_, fun r hr h19 => (g_untouched base g sp fl V lo_1 hi_1 lo_18 hi_18 r hr (Or.inr h19)).2.2.2,
          ?_⟩
  · rw [h39_0, ht_eq, hov_eq]
  · rw [← hV]; exact hblk

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScFromBytes
end
