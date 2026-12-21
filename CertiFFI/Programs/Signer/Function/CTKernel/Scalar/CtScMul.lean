/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScMulBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.MulMath
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMulP234
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math

/-! Phase 2 joined proof for `ct_sc_mul` (240 words, 268 straight-line instructions,
aliasing-safe): joins D2936-generated `CtScMulBlocks.block0` to `Scalar.Math.scMul`
via `Scalar.MulMath.mulModel_eq_scMul`, with full AAPCS64 callee-saved register (`x19..x30`),
`SP_EL0`, and 48-byte stack-frame + output memory accounting. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScMul
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScMulBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.MulMath
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMulP234
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Sail ArmFull

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-! ## Stack-frame patch & `ReadOK` preservation helpers -/

/-- Three 16-byte callee-save stores emitted by `ct_sc_mul`'s prologue at `[sp - 48 .. sp - 1]`. -/
def patchLimbs4 (V : Bytes) (rPtr : BitVec 64) (v : Limbs4) : Bytes :=
  patch (patch V rPtr 16 (fun j => (KitStp.stpLE v.d0 v.d1).extractLsb' (8 * j) 8))
    (rPtr + 16#64) 16 (fun j => (KitStp.stpLE v.d2 v.d3).extractLsb' (8 * j) 8)

def patchStack48 (V : Bytes) (sp v24 v23 v22 v21 v20 v19 : BitVec 64) : Bytes :=
  patch (patch (patch V (sp + (-48#64)) 16 (fun j => (KitStp.stpLE v24 v23).extractLsb' (8 * j) 8))
    (sp + (-32#64)) 16 (fun j => (KitStp.stpLE v22 v21).extractLsb' (8 * j) 8))
    (sp + (-16#64)) 16 (fun j => (KitStp.stpLE v20 v19).extractLsb' (8 * j) 8)

/-- Two address ranges `[a .. a + n)` and `[b .. b + m)` do not overlap mod `2^64`. -/
def Disjoint64 (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) : Prop :=
  ∀ j < m, n ≤ ((b + BitVec.ofNat 64 j) - a).toNat

private theorem readOK_patch_disjoint {s₀ : State} {V : Bytes} {a b : BitVec 64} {n m : Nat}
    {f : Nat → BitVec 8} {d : BitVec (m * 8)}
    (hR : ReadOK s₀ V b m d) (hD : Disjoint64 a n b m) :
    ReadOK s₀ (patch V a n f) b m d where
  bytes := fun j hj => by
    unfold patch
    have hge := hD j hj
    have hnot : ¬ ((b + BitVec.ofNat 64 j - a).toNat < n) := Nat.not_lt.mpr hge
    simp only [hnot, ↓reduceIte]
    exact hR.bytes j hj
  normal := hR.normal
  low := hR.low

private theorem stpLE_eq_pair16 (lo hi : BitVec 64) : KitStp.stpLE lo hi = pair16 lo hi := rfl

private theorem readOK_patch_stp16 {s₀ : State} {V : Bytes} {a lo hi : BitVec 64}
    (hNorm : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (a + BitVec.ofNat 64 j))
    (hLow : a.toNat + 16 ≤ 2 ^ 55) :
    ReadOK s₀ (patch V a 16 (fun j => (KitStp.stpLE lo hi).extractLsb' (8 * j) 8)) a 16 (pair16 lo hi) where
  bytes := fun j hj => by
    unfold patch
    have hsub : (a + BitVec.ofNat 64 j - a).toNat = j := by
      rw [show a + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hsub, hj, ↓reduceIte]; rfl
  normal := hNorm
  low := hLow

private theorem stpPre_off_48 : LoadStore.StpPre.offset ⟨1, 122, 23, 31, 24⟩ = (-48#64) := by decide +kernel
private theorem stpOff_16 : LoadStore.StpOffset.offset ⟨1, 2, 21, 31, 22⟩ = 16#64 := by decide +kernel
private theorem stpOff_32 : LoadStore.StpOffset.offset ⟨1, 4, 19, 31, 20⟩ = 32#64 := by decide +kernel
private theorem stpOff_0r : LoadStore.StpOffset.offset ⟨1, 0, 9, 0, 8⟩ = 0#64 := by decide +kernel
private theorem stpOff_16r : LoadStore.StpOffset.offset ⟨1, 2, 9, 0, 8⟩ = 16#64 := by decide +kernel
private theorem ldpOff_0a : LoadStore.LdpOffset.offset ⟨1, 0, 14, 1, 10⟩ = 0#64 := by decide +kernel
private theorem ldpOff_0b : LoadStore.LdpOffset.offset ⟨1, 0, 13, 2, 12⟩ = 0#64 := by decide +kernel
private theorem ldpOff_16a : LoadStore.LdpOffset.offset ⟨1, 2, 16, 1, 15⟩ = 16#64 := by decide +kernel
private theorem ldpOff_16b : LoadStore.LdpOffset.offset ⟨1, 2, 8, 2, 9⟩ = 16#64 := by decide +kernel
private theorem ldpOff_16s : LoadStore.LdpOffset.offset ⟨1, 2, 21, 31, 22⟩ = 16#64 := by decide +kernel
private theorem ldpOff_32s : LoadStore.LdpOffset.offset ⟨1, 4, 19, 31, 20⟩ = 32#64 := by decide +kernel
private theorem ldpPost_off_48 : LoadStore.LdpPost.offset ⟨1, 6, 23, 31, 24⟩ = 48#64 := by decide +kernel

private theorem align_bits16_toNat (x : BitVec 64) :
    (ArmFull.Functions.Align_bits x 16).toNat = (x.toNat / 16) * 16 := by
  unfold ArmFull.Functions.Align_bits ArmFull.Functions.Align_int ArmFull.Functions.Slice_int
    ArmFull.Functions.fdiv_int Sail.BitVec.castWidth Sail.BitVec.toNatInt get_slice_int
  have hlt1 : ((Int.ofNat x.toNat <b (0 : Int)) : Bool) = false :=
    decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg x.toNat))
  have hlt2 : (((16 : Int) <b (0 : Int)) : Bool) = false := by decide
  simp only [↓reduceDIte, BitVec.length, show Int.toNatChecked 0 = 0 by decide,
    hlt1, hlt2, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hx := x.isLt
  have ht : (Int.ofNat x.toNat).tdiv (16 : Int) = Int.ofNat (x.toNat / 16) := rfl
  have hnn : Int.ofNat (x.toNat / 16) * (16 : Int) = Int.ofNat ((x.toNat / 16) * 16) := rfl
  rw [ht, hnn]
  change (((x.toNat / 16) * 16) % 2 ^ 65) % 2 ^ 64 = (x.toNat / 16) * 16
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem align16_add_mul16 (sp : BitVec 64) (d : BitVec 64) (hd : d.toNat % 16 = 0)
    (hsp : (sp != ArmFull.Functions.Align_bits sp 16) = false) :
    ((sp + d) != ArmFull.Functions.Align_bits (sp + d) 16) = false ∧
    Mem.Store.isAligned (sp + d) 16 = true ∧
    Mem.Store.isAligned (sp + d) 8 = true := by
  have h0 : sp = ArmFull.Functions.Align_bits sp 16 := by
    have h1 : (sp == ArmFull.Functions.Align_bits sp 16) = true := by
      unfold bne at hsp; cases h : (sp == ArmFull.Functions.Align_bits sp 16) <;> simp_all
    exact eq_of_beq h1
  have hmod_sp : sp.toNat % 16 = 0 := by
    have h1 := congrArg BitVec.toNat h0
    rw [align_bits16_toNat] at h1; omega
  have hmod_sum : (sp + d).toNat % 16 = 0 := by
    rw [BitVec.toNat_add]; omega
  refine ⟨?_, ?_, ?_⟩
  · have heq : sp + d = ArmFull.Functions.Align_bits (sp + d) 16 := by
      apply BitVec.eq_of_toNat_eq; rw [align_bits16_toNat]; omega
    rw [← heq]; simp [bne]
  · unfold Mem.Store.isAligned; rw [hmod_sum]; rfl
  · unfold Mem.Store.isAligned; rw [show (sp + d).toNat % 8 = 0 by omega]; rfl

private theorem ne_0_25 {r k : Nat} (hr : r < 31) (h : r = 0 ∨ 25 ≤ r) (hk : (1 ≤ k ∧ k ≤ 24) ∨ k = 31) : r ≠ k := by omega
private theorem cases_19_24 {r : Nat} (h19 : 19 ≤ r) (h25 : ¬ 25 ≤ r) : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 := by omega
private theorem ne_21_22 {r k : Nat} (h : r = 21 ∨ r = 22) (hk : k ≠ 21 ∧ k ≠ 22) : r ≠ k := by omega
private theorem ne_19_20 {r k : Nat} (h : r = 19 ∨ r = 20) (hk : k ≠ 19 ∧ k ≠ 20) : r ≠ k := by omega

/-! ## Untouched & callee-saved register preservation across `b0_g_0..268` -/

private theorem g_preserve_0_67 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 0 ∨ 25 ≤ r) :
    (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
  have h2 : (b0_g_2 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_2; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), gpr_set_ne hr (ne_0_25 hr hout (by decide))]
  have h4 : (b0_g_4 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_4; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), gpr_set_ne hr (ne_0_25 hr hout (by decide)), h2]
  have h6 : (b0_g_6 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_6; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), gpr_set_ne hr (ne_0_25 hr hout (by decide)), h4]
  have h7 : (b0_g_7 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_7; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), gpr_set_ne hr (ne_0_25 hr hout (by decide)), h6]
  have h8 : (b0_g_8 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_8; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h7]
  have h9 : (b0_g_9 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_9; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h8]
  have h10 : (b0_g_10 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_10; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h9]
  have h11 : (b0_g_11 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_11; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h10]
  have h12 : (b0_g_12 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_12; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h11]
  have h13 : (b0_g_13 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_13; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h12]
  have h14 : (b0_g_14 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_14; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h13]
  have h15 : (b0_g_15 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_15; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h14]
  have h16 : (b0_g_16 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_16; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h15]
  have h17 : (b0_g_17 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_17; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h16]
  have h18 : (b0_g_18 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_18; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h17]
  have h19 : (b0_g_19 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_19; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_0_25 hr hout (by decide)), h18]
  have h20 : (b0_g_20 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_20; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h19]
  have h21 : (b0_g_21 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_21; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h20]
  have h22 : (b0_g_22 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_22; rw [gpr_set_ne hr (by change r ≠ 3; exact ne_0_25 hr hout (by decide)), h21]
  have h23 : (b0_g_23 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_23; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h22]
  have h24 : (b0_g_24 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_24; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h23]
  have h25 : (b0_g_25 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_25; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h24]
  have h26 : (b0_g_26 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_26; rw [gpr_set_ne hr (by change r ≠ 2; exact ne_0_25 hr hout (by decide)), h25]
  have h27 : (b0_g_27 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_27; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h26]
  have h28 : (b0_g_28 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_28; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h27]
  have h29 : (b0_g_29 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_29; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h28]
  have h30 : (b0_g_30 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_30; rw [gpr_set_ne hr (by change r ≠ 3; exact ne_0_25 hr hout (by decide)), h29]
  have h31 : (b0_g_31 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_31; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h30]
  have h32 : (b0_g_32 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_32; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h31]
  have h33 : (b0_g_33 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_33; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h32]
  have h34 : (b0_g_34 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_34; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h33]
  have h35 : (b0_g_35 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_35; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_0_25 hr hout (by decide)), h34]
  have h36 : (b0_g_36 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_36; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h35]
  have h37 : (b0_g_37 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_37; rw [gpr_set_ne hr (by change r ≠ 19; exact ne_0_25 hr hout (by decide)), h36]
  have h38 : (b0_g_38 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_38; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h37]
  have h39 : (b0_g_39 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_39; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h38]
  have h40 : (b0_g_40 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_40; rw [gpr_set_ne hr (by change r ≠ 1; exact ne_0_25 hr hout (by decide)), h39]
  have h41 : (b0_g_41 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_41; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h40]
  have h42 : (b0_g_42 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_42; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h41]
  have h43 : (b0_g_43 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_43; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h42]
  have h44 : (b0_g_44 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_44; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h43]
  have h45 : (b0_g_45 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_45; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h44]
  have h46 : (b0_g_46 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_46; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h45]
  have h47 : (b0_g_47 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_47; rw [gpr_set_ne hr (by change r ≠ 3; exact ne_0_25 hr hout (by decide)), h46]
  have h48 : (b0_g_48 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_48; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h47]
  have h49 : (b0_g_49 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_49; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h48]
  have h50 : (b0_g_50 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_50; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h49]
  have h51 : (b0_g_51 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_51; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h50]
  have h52 : (b0_g_52 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_52; rw [gpr_set_ne hr (by change r ≠ 21; exact ne_0_25 hr hout (by decide)), h51]
  have h53 : (b0_g_53 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_53; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h52]
  have h54 : (b0_g_54 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_54; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h53]
  have h55 : (b0_g_55 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_55; rw [gpr_set_ne hr (by change r ≠ 21; exact ne_0_25 hr hout (by decide)), h54]
  have h56 : (b0_g_56 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_56; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h55]
  have h57 : (b0_g_57 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_57; rw [gpr_set_ne hr (by change r ≠ 1; exact ne_0_25 hr hout (by decide)), h56]
  have h58 : (b0_g_58 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_58; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h57]
  have h59 : (b0_g_59 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_59; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h58]
  have h60 : (b0_g_60 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_60; rw [gpr_set_ne hr (by change r ≠ 18; exact ne_0_25 hr hout (by decide)), h59]
  have h61 : (b0_g_61 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_61; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h60]
  have h62 : (b0_g_62 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_62; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h61]
  have h63 : (b0_g_63 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_63; rw [gpr_set_ne hr (by change r ≠ 5; exact ne_0_25 hr hout (by decide)), h62]
  have h64 : (b0_g_64 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_64; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h63]
  have h65 : (b0_g_65 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_65; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h64]
  have h66 : (b0_g_66 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_66; rw [gpr_set_ne hr (by change r ≠ 15; exact ne_0_25 hr hout (by decide)), h65]
  have h67 : (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
    unfold b0_g_67; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h66]
  exact h67
private theorem g_preserve_67_134 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 0 ∨ 25 ≤ r) :
    (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
  have h68 : (b0_g_68 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_68; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide))]
  have h69 : (b0_g_69 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_69; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h68]
  have h70 : (b0_g_70 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_70; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h69]
  have h71 : (b0_g_71 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_71; rw [gpr_set_ne hr (by change r ≠ 1; exact ne_0_25 hr hout (by decide)), h70]
  have h72 : (b0_g_72 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_72; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h71]
  have h73 : (b0_g_73 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_73; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h72]
  have h74 : (b0_g_74 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_74; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h73]
  have h75 : (b0_g_75 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_75; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h74]
  have h76 : (b0_g_76 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_76; rw [gpr_set_ne hr (by change r ≠ 18; exact ne_0_25 hr hout (by decide)), h75]
  have h77 : (b0_g_77 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_77; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h76]
  have h78 : (b0_g_78 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_78; rw [gpr_set_ne hr (by change r ≠ 2; exact ne_0_25 hr hout (by decide)), h77]
  have h79 : (b0_g_79 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_79; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h78]
  have h80 : (b0_g_80 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_80; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h79]
  have h81 : (b0_g_81 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_81; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h80]
  have h82 : (b0_g_82 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_82; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h81]
  have h83 : (b0_g_83 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_83; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h82]
  have h84 : (b0_g_84 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_84; rw [gpr_set_ne hr (by change r ≠ 16; exact ne_0_25 hr hout (by decide)), h83]
  have h85 : (b0_g_85 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_85; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h84]
  have h86 : (b0_g_86 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_86; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h85]
  have h87 : (b0_g_87 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_87; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h86]
  have h88 : (b0_g_88 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_88; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h87]
  have h89 : (b0_g_89 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_89; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_0_25 hr hout (by decide)), h88]
  have h90 : (b0_g_90 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_90; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h89]
  have h91 : (b0_g_91 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_91; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h90]
  have h92 : (b0_g_92 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_92; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h91]
  have h93 : (b0_g_93 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_93; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h92]
  have h94 : (b0_g_94 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_94; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h93]
  have h95 : (b0_g_95 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_95; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h94]
  have h96 : (b0_g_96 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_96; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h95]
  have h97 : (b0_g_97 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_97; rw [gpr_set_ne hr (by change r ≠ 3; exact ne_0_25 hr hout (by decide)), h96]
  have h98 : (b0_g_98 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_98; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h97]
  have h99 : (b0_g_99 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_99; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h98]
  have h100 : (b0_g_100 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_100; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_0_25 hr hout (by decide)), h99]
  have h101 : (b0_g_101 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_101; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h100]
  have h102 : (b0_g_102 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_102; rw [gpr_set_ne hr (by change r ≠ 18; exact ne_0_25 hr hout (by decide)), h101]
  have h103 : (b0_g_103 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_103; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h102]
  have h104 : (b0_g_104 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_104; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h103]
  have h105 : (b0_g_105 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_105; rw [gpr_set_ne hr (by change r ≠ 3; exact ne_0_25 hr hout (by decide)), h104]
  have h106 : (b0_g_106 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_106; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h105]
  have h107 : (b0_g_107 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_107; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h106]
  have h108 : (b0_g_108 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_108; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h107]
  have h109 : (b0_g_109 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_109; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h108]
  have h110 : (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_110; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), gpr_set_ne hr (ne_0_25 hr hout (by decide)), h109]
  have h111 : (b0_g_111 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_111; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h110]
  have h112 : (b0_g_112 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_112; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h111]
  have h113 : (b0_g_113 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_113; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h112]
  have h114 : (b0_g_114 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_114; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h113]
  have h115 : (b0_g_115 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_115; rw [gpr_set_ne hr (by change r ≠ 19; exact ne_0_25 hr hout (by decide)), h114]
  have h116 : (b0_g_116 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_116; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h115]
  have h117 : (b0_g_117 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_117; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h116]
  have h118 : (b0_g_118 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_118; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h117]
  have h119 : (b0_g_119 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_119; rw [gpr_set_ne hr (by change r ≠ 3; exact ne_0_25 hr hout (by decide)), h118]
  have h120 : (b0_g_120 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_120; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h119]
  have h121 : (b0_g_121 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_121; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h120]
  have h122 : (b0_g_122 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_122; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h121]
  have h123 : (b0_g_123 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_123; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h122]
  have h124 : (b0_g_124 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_124; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h123]
  have h125 : (b0_g_125 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_125; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h124]
  have h126 : (b0_g_126 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_126; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h125]
  have h127 : (b0_g_127 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_127; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h126]
  have h128 : (b0_g_128 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_128; rw [gpr_set_ne hr (by change r ≠ 5; exact ne_0_25 hr hout (by decide)), h127]
  have h129 : (b0_g_129 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_129; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h128]
  have h130 : (b0_g_130 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_130; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h129]
  have h131 : (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_131; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), gpr_set_ne hr (ne_0_25 hr hout (by decide)), h130]
  have h132 : (b0_g_132 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_132; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h131]
  have h133 : (b0_g_133 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_133; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h132]
  have h134 : (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_134; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h133]
  exact h134
private theorem g_preserve_134_201 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 0 ∨ 25 ≤ r) :
    (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
  have h135 : (b0_g_135 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_135; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide))]
  have h136 : (b0_g_136 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_136; rw [gpr_set_ne hr (by change r ≠ 1; exact ne_0_25 hr hout (by decide)), h135]
  have h137 : (b0_g_137 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_137; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h136]
  have h138 : (b0_g_138 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_138; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h137]
  have h139 : (b0_g_139 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_139; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h138]
  have h140 : (b0_g_140 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_140; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h139]
  have h141 : (b0_g_141 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_141; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h140]
  have h142 : (b0_g_142 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_142; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h141]
  have h143 : (b0_g_143 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_143; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_0_25 hr hout (by decide)), h142]
  have h144 : (b0_g_144 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_144; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h143]
  have h145 : (b0_g_145 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_145; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h144]
  have h146 : (b0_g_146 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_146; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h145]
  have h147 : (b0_g_147 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_147; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h146]
  have h148 : (b0_g_148 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_148; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h147]
  have h149 : (b0_g_149 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_149; rw [gpr_set_ne hr (by change r ≠ 16; exact ne_0_25 hr hout (by decide)), h148]
  have h150 : (b0_g_150 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_150; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h149]
  have h151 : (b0_g_151 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_151; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h150]
  have h152 : (b0_g_152 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_152; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h151]
  have h153 : (b0_g_153 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_153; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h152]
  have h154 : (b0_g_154 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_154; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_0_25 hr hout (by decide)), h153]
  have h155 : (b0_g_155 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_155; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h154]
  have h156 : (b0_g_156 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_156; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h155]
  have h157 : (b0_g_157 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_157; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h156]
  have h158 : (b0_g_158 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_158; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h157]
  have h159 : (b0_g_159 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_159; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h158]
  have h160 : (b0_g_160 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_160; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h159]
  have h161 : (b0_g_161 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_161; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h160]
  have h162 : (b0_g_162 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_162; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h161]
  have h163 : (b0_g_163 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_163; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h162]
  have h164 : (b0_g_164 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_164; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h163]
  have h165 : (b0_g_165 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_165; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h164]
  have h166 : (b0_g_166 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_166; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h165]
  have h167 : (b0_g_167 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_167; rw [gpr_set_ne hr (by change r ≠ 5; exact ne_0_25 hr hout (by decide)), h166]
  have h168 : (b0_g_168 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_168; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h167]
  have h169 : (b0_g_169 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_169; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h168]
  have h170 : (b0_g_170 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_170; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h169]
  have h171 : (b0_g_171 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_171; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h170]
  have h172 : (b0_g_172 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_172; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h171]
  have h173 : (b0_g_173 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_173; rw [gpr_set_ne hr (by change r ≠ 10; exact ne_0_25 hr hout (by decide)), h172]
  have h174 : (b0_g_174 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_174; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h173]
  have h175 : (b0_g_175 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_175; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h174]
  have h176 : (b0_g_176 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_176; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h175]
  have h177 : (b0_g_177 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_177; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_0_25 hr hout (by decide)), h176]
  have h178 : (b0_g_178 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_178; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h177]
  have h179 : (b0_g_179 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_179; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h178]
  have h180 : (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_180; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h179]
  have h181 : (b0_g_181 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_181; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h180]
  have h182 : (b0_g_182 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_182; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_0_25 hr hout (by decide)), h181]
  have h183 : (b0_g_183 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_183; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h182]
  have h184 : (b0_g_184 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_184; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_0_25 hr hout (by decide)), h183]
  have h185 : (b0_g_185 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_185; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h184]
  have h186 : (b0_g_186 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_186; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h185]
  have h187 : (b0_g_187 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_187; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h186]
  have h188 : (b0_g_188 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_188; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_0_25 hr hout (by decide)), h187]
  have h189 : (b0_g_189 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_189; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h188]
  have h190 : (b0_g_190 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_190; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_0_25 hr hout (by decide)), h189]
  have h191 : (b0_g_191 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_191; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_0_25 hr hout (by decide)), h190]
  have h192 : (b0_g_192 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_192; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h191]
  have h193 : (b0_g_193 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_193; rw [gpr_set_ne hr (by change r ≠ 15; exact ne_0_25 hr hout (by decide)), h192]
  have h194 : (b0_g_194 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_194; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h193]
  have h195 : (b0_g_195 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_195; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h194]
  have h196 : (b0_g_196 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_196; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h195]
  have h197 : (b0_g_197 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_197; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h196]
  have h198 : (b0_g_198 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_198; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h197]
  have h199 : (b0_g_199 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_199; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h198]
  have h200 : (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_200; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h199]
  have h201 : (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_201; rw [gpr_set_ne hr (by change r ≠ 16; exact ne_0_25 hr hout (by decide)), h200]
  exact h201
private theorem g_preserve_201_263 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 0 ∨ 25 ≤ r) :
    (b0_g_263 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
  have h202 : (b0_g_202 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_202; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide))]
  have h203 : (b0_g_203 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_203; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_0_25 hr hout (by decide)), h202]
  have h204 : (b0_g_204 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_204; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h203]
  have h205 : (b0_g_205 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_205; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h204]
  have h206 : (b0_g_206 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_206; rw [gpr_set_ne hr (by change r ≠ 15; exact ne_0_25 hr hout (by decide)), h205]
  have h207 : (b0_g_207 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_207; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h206]
  have h208 : (b0_g_208 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_208; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h207]
  have h209 : (b0_g_209 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_209; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_0_25 hr hout (by decide)), h208]
  have h210 : (b0_g_210 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_210; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h209]
  have h211 : (b0_g_211 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_211; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h210]
  have h212 : (b0_g_212 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_212; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_0_25 hr hout (by decide)), h211]
  have h213 : (b0_g_213 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_213; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_0_25 hr hout (by decide)), h212]
  have h214 : (b0_g_214 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_214; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h213]
  have h215 : (b0_g_215 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_215; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h214]
  have h216 : (b0_g_216 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_216; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h215]
  have h217 : (b0_g_217 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_217; rw [gpr_set_ne hr (by change r ≠ 10; exact ne_0_25 hr hout (by decide)), h216]
  have h218 : (b0_g_218 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_218; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h217]
  have h219 : (b0_g_219 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_219; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h218]
  have h220 : (b0_g_220 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_220; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_0_25 hr hout (by decide)), h219]
  have h221 : (b0_g_221 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_221; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h220]
  have h222 : (b0_g_222 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_222; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h221]
  have h223 : (b0_g_223 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_223; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h222]
  have h224 : (b0_g_224 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_224; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h223]
  have h225 : (b0_g_225 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_225; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h224]
  have h226 : (b0_g_226 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_226; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h225]
  have h227 : (b0_g_227 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_227; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h226]
  have h228 : (b0_g_228 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_228; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_0_25 hr hout (by decide)), h227]
  have h229 : (b0_g_229 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_229; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h228]
  have h230 : (b0_g_230 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_230; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h229]
  have h231 : (b0_g_231 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_231; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h230]
  have h232 : (b0_g_232 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_232; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h231]
  have h233 : (b0_g_233 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_233; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_0_25 hr hout (by decide)), h232]
  have h234 : (b0_g_234 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_234; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h233]
  have h235 : (b0_g_235 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_235; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h234]
  have h236 : (b0_g_236 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_236; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h235]
  have h237 : (b0_g_237 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_237; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h236]
  have h238 : (b0_g_238 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_238; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_0_25 hr hout (by decide)), h237]
  have h239 : (b0_g_239 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_239; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h238]
  have h240 : (b0_g_240 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_240; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h239]
  have h241 : (b0_g_241 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_241; rw [gpr_set_ne hr (by change r ≠ 11; exact ne_0_25 hr hout (by decide)), h240]
  have h242 : (b0_g_242 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_242; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_0_25 hr hout (by decide)), h241]
  have h243 : (b0_g_243 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_243; rw [gpr_set_ne hr (by change r ≠ 10; exact ne_0_25 hr hout (by decide)), h242]
  have h244 : (b0_g_244 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_244; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_0_25 hr hout (by decide)), h243]
  have h245 : (b0_g_245 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_245; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h244]
  have h246 : (b0_g_246 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_246; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h245]
  have h247 : (b0_g_247 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_247; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h246]
  have h248 : (b0_g_248 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_248; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h247]
  have h249 : (b0_g_249 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_249; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_0_25 hr hout (by decide)), h248]
  have h250 : (b0_g_250 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_250; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h249]
  have h251 : (b0_g_251 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_251; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h250]
  have h252 : (b0_g_252 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_252; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h251]
  have h253 : (b0_g_253 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_253; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h252]
  have h254 : (b0_g_254 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_254; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_0_25 hr hout (by decide)), h253]
  have h255 : (b0_g_255 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_255; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h254]
  have h256 : (b0_g_256 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_256; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h255]
  have h257 : (b0_g_257 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_257; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h256]
  have h258 : (b0_g_258 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_258; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h257]
  have h259 : (b0_g_259 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_259; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_0_25 hr hout (by decide)), h258]
  have h260 : (b0_g_260 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_260; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h259]
  have h261 : (b0_g_261 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_261; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), h260]
  have h262 : (b0_g_262 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_262; rw [gpr_set_ne hr (by change r ≠ 8; exact ne_0_25 hr hout (by decide)), h261]
  have h263 : (b0_g_263 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_263; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_0_25 hr hout (by decide)), h262]
  exact h263
private theorem g_preserve_263_266 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 0 ∨ 25 ≤ r) :
    (b0_g_266 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_263 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
  have h265 : (b0_g_265 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_263 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_265; rw [gpr_set_ne hr (by change r ≠ 8; exact ne_0_25 hr hout (by decide))]
  have h266 : (b0_g_266 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_263 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_266; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_0_25 hr hout (by decide)), h265]
  exact h266
private theorem g_preserve_266_268 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 0 ∨ 25 ≤ r) :
    (b0_g_268 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_266 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
  have h268 : (b0_g_268 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_266 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_268; rw [gpr_set_ne hr (ne_0_25 hr hout (by decide)), gpr_set_ne hr (ne_0_25 hr hout (by decide))]
  exact h268
private theorem g_preserve_110_180_2122 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 21 ∨ r = 22) :
    (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
  have h111 : (b0_g_111 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_111; rw [gpr_set_ne hr (ne_21_22 hout (by decide))]
  have h112 : (b0_g_112 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_112; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h111]
  have h113 : (b0_g_113 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_113; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h112]
  have h114 : (b0_g_114 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_114; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h113]
  have h115 : (b0_g_115 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_115; rw [gpr_set_ne hr (by change r ≠ 19; exact ne_21_22 hout (by decide)), h114]
  have h116 : (b0_g_116 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_116; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h115]
  have h117 : (b0_g_117 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_117; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h116]
  have h118 : (b0_g_118 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_118; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h117]
  have h119 : (b0_g_119 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_119; rw [gpr_set_ne hr (by change r ≠ 3; exact ne_21_22 hout (by decide)), h118]
  have h120 : (b0_g_120 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_120; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h119]
  have h121 : (b0_g_121 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_121; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h120]
  have h122 : (b0_g_122 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_122; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h121]
  have h123 : (b0_g_123 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_123; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h122]
  have h124 : (b0_g_124 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_124; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h123]
  have h125 : (b0_g_125 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_125; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h124]
  have h126 : (b0_g_126 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_126; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h125]
  have h127 : (b0_g_127 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_127; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h126]
  have h128 : (b0_g_128 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_128; rw [gpr_set_ne hr (by change r ≠ 5; exact ne_21_22 hout (by decide)), h127]
  have h129 : (b0_g_129 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_129; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h128]
  have h130 : (b0_g_130 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_130; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h129]
  have h131 : (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_131; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), gpr_set_ne hr (ne_21_22 hout (by decide)), h130]
  have h132 : (b0_g_132 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_132; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h131]
  have h133 : (b0_g_133 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_133; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h132]
  have h134 : (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_134; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h133]
  have h135 : (b0_g_135 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_135; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h134]
  have h136 : (b0_g_136 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_136; rw [gpr_set_ne hr (by change r ≠ 1; exact ne_21_22 hout (by decide)), h135]
  have h137 : (b0_g_137 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_137; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h136]
  have h138 : (b0_g_138 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_138; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h137]
  have h139 : (b0_g_139 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_139; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h138]
  have h140 : (b0_g_140 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_140; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h139]
  have h141 : (b0_g_141 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_141; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h140]
  have h142 : (b0_g_142 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_142; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h141]
  have h143 : (b0_g_143 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_143; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_21_22 hout (by decide)), h142]
  have h144 : (b0_g_144 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_144; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h143]
  have h145 : (b0_g_145 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_145; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h144]
  have h146 : (b0_g_146 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_146; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h145]
  have h147 : (b0_g_147 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_147; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h146]
  have h148 : (b0_g_148 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_148; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h147]
  have h149 : (b0_g_149 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_149; rw [gpr_set_ne hr (by change r ≠ 16; exact ne_21_22 hout (by decide)), h148]
  have h150 : (b0_g_150 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_150; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h149]
  have h151 : (b0_g_151 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_151; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h150]
  have h152 : (b0_g_152 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_152; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h151]
  have h153 : (b0_g_153 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_153; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h152]
  have h154 : (b0_g_154 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_154; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_21_22 hout (by decide)), h153]
  have h155 : (b0_g_155 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_155; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h154]
  have h156 : (b0_g_156 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_156; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h155]
  have h157 : (b0_g_157 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_157; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h156]
  have h158 : (b0_g_158 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_158; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h157]
  have h159 : (b0_g_159 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_159; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h158]
  have h160 : (b0_g_160 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_160; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h159]
  have h161 : (b0_g_161 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_161; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h160]
  have h162 : (b0_g_162 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_162; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h161]
  have h163 : (b0_g_163 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_163; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h162]
  have h164 : (b0_g_164 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_164; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h163]
  have h165 : (b0_g_165 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_165; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h164]
  have h166 : (b0_g_166 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_166; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h165]
  have h167 : (b0_g_167 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_167; rw [gpr_set_ne hr (by change r ≠ 5; exact ne_21_22 hout (by decide)), h166]
  have h168 : (b0_g_168 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_168; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h167]
  have h169 : (b0_g_169 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_169; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h168]
  have h170 : (b0_g_170 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_170; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h169]
  have h171 : (b0_g_171 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_171; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h170]
  have h172 : (b0_g_172 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_172; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h171]
  have h173 : (b0_g_173 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_173; rw [gpr_set_ne hr (by change r ≠ 10; exact ne_21_22 hout (by decide)), h172]
  have h174 : (b0_g_174 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_174; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h173]
  have h175 : (b0_g_175 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_175; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h174]
  have h176 : (b0_g_176 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_176; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h175]
  have h177 : (b0_g_177 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_177; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_21_22 hout (by decide)), h176]
  have h178 : (b0_g_178 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_178; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h177]
  have h179 : (b0_g_179 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_179; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h178]
  have h180 : (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_110 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_180; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h179]
  exact h180
private theorem g_preserve_180_268_2122 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 21 ∨ r = 22) :
    (b0_g_268 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
  have h181 : (b0_g_181 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_181; rw [gpr_set_ne hr (ne_21_22 hout (by decide))]
  have h182 : (b0_g_182 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_182; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_21_22 hout (by decide)), h181]
  have h183 : (b0_g_183 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_183; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h182]
  have h184 : (b0_g_184 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_184; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_21_22 hout (by decide)), h183]
  have h185 : (b0_g_185 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_185; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h184]
  have h186 : (b0_g_186 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_186; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h185]
  have h187 : (b0_g_187 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_187; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h186]
  have h188 : (b0_g_188 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_188; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_21_22 hout (by decide)), h187]
  have h189 : (b0_g_189 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_189; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h188]
  have h190 : (b0_g_190 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_190; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_21_22 hout (by decide)), h189]
  have h191 : (b0_g_191 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_191; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_21_22 hout (by decide)), h190]
  have h192 : (b0_g_192 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_192; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h191]
  have h193 : (b0_g_193 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_193; rw [gpr_set_ne hr (by change r ≠ 15; exact ne_21_22 hout (by decide)), h192]
  have h194 : (b0_g_194 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_194; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h193]
  have h195 : (b0_g_195 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_195; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h194]
  have h196 : (b0_g_196 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_196; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h195]
  have h197 : (b0_g_197 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_197; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h196]
  have h198 : (b0_g_198 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_198; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h197]
  have h199 : (b0_g_199 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_199; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h198]
  have h200 : (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_200; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h199]
  have h201 : (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_201; rw [gpr_set_ne hr (by change r ≠ 16; exact ne_21_22 hout (by decide)), h200]
  have h202 : (b0_g_202 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_202; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h201]
  have h203 : (b0_g_203 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_203; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_21_22 hout (by decide)), h202]
  have h204 : (b0_g_204 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_204; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h203]
  have h205 : (b0_g_205 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_205; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h204]
  have h206 : (b0_g_206 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_206; rw [gpr_set_ne hr (by change r ≠ 15; exact ne_21_22 hout (by decide)), h205]
  have h207 : (b0_g_207 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_207; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h206]
  have h208 : (b0_g_208 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_208; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h207]
  have h209 : (b0_g_209 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_209; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_21_22 hout (by decide)), h208]
  have h210 : (b0_g_210 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_210; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h209]
  have h211 : (b0_g_211 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_211; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h210]
  have h212 : (b0_g_212 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_212; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_21_22 hout (by decide)), h211]
  have h213 : (b0_g_213 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_213; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_21_22 hout (by decide)), h212]
  have h214 : (b0_g_214 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_214; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h213]
  have h215 : (b0_g_215 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_215; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h214]
  have h216 : (b0_g_216 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_216; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h215]
  have h217 : (b0_g_217 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_217; rw [gpr_set_ne hr (by change r ≠ 10; exact ne_21_22 hout (by decide)), h216]
  have h218 : (b0_g_218 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_218; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h217]
  have h219 : (b0_g_219 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_219; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h218]
  have h220 : (b0_g_220 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_220; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_21_22 hout (by decide)), h219]
  have h221 : (b0_g_221 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_221; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h220]
  have h222 : (b0_g_222 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_222; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h221]
  have h223 : (b0_g_223 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_223; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h222]
  have h224 : (b0_g_224 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_224; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h223]
  have h225 : (b0_g_225 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_225; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h224]
  have h226 : (b0_g_226 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_226; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h225]
  have h227 : (b0_g_227 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_227; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h226]
  have h228 : (b0_g_228 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_228; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_21_22 hout (by decide)), h227]
  have h229 : (b0_g_229 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_229; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h228]
  have h230 : (b0_g_230 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_230; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h229]
  have h231 : (b0_g_231 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_231; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h230]
  have h232 : (b0_g_232 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_232; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h231]
  have h233 : (b0_g_233 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_233; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_21_22 hout (by decide)), h232]
  have h234 : (b0_g_234 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_234; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h233]
  have h235 : (b0_g_235 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_235; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h234]
  have h236 : (b0_g_236 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_236; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h235]
  have h237 : (b0_g_237 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_237; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h236]
  have h238 : (b0_g_238 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_238; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_21_22 hout (by decide)), h237]
  have h239 : (b0_g_239 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_239; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h238]
  have h240 : (b0_g_240 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_240; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h239]
  have h241 : (b0_g_241 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_241; rw [gpr_set_ne hr (by change r ≠ 11; exact ne_21_22 hout (by decide)), h240]
  have h242 : (b0_g_242 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_242; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_21_22 hout (by decide)), h241]
  have h243 : (b0_g_243 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_243; rw [gpr_set_ne hr (by change r ≠ 10; exact ne_21_22 hout (by decide)), h242]
  have h244 : (b0_g_244 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_244; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_21_22 hout (by decide)), h243]
  have h245 : (b0_g_245 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_245; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h244]
  have h246 : (b0_g_246 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_246; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h245]
  have h247 : (b0_g_247 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_247; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h246]
  have h248 : (b0_g_248 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_248; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h247]
  have h249 : (b0_g_249 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_249; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_21_22 hout (by decide)), h248]
  have h250 : (b0_g_250 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_250; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h249]
  have h251 : (b0_g_251 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_251; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h250]
  have h252 : (b0_g_252 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_252; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h251]
  have h253 : (b0_g_253 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_253; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h252]
  have h254 : (b0_g_254 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_254; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_21_22 hout (by decide)), h253]
  have h255 : (b0_g_255 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_255; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h254]
  have h256 : (b0_g_256 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_256; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h255]
  have h257 : (b0_g_257 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_257; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h256]
  have h258 : (b0_g_258 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_258; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h257]
  have h259 : (b0_g_259 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_259; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_21_22 hout (by decide)), h258]
  have h260 : (b0_g_260 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_260; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h259]
  have h261 : (b0_g_261 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_261; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), h260]
  have h262 : (b0_g_262 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_262; rw [gpr_set_ne hr (by change r ≠ 8; exact ne_21_22 hout (by decide)), h261]
  have h263 : (b0_g_263 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_263; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_21_22 hout (by decide)), h262]
  have h265 : (b0_g_265 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_265; rw [gpr_set_ne hr (by change r ≠ 8; exact ne_21_22 hout (by decide)), h263]
  have h266 : (b0_g_266 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_266; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_21_22 hout (by decide)), h265]
  have h268 : (b0_g_268 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_268; rw [gpr_set_ne hr (ne_21_22 hout (by decide)), gpr_set_ne hr (ne_21_22 hout (by decide)), h266]
  exact h268
private theorem g_preserve_131_200_1920 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 19 ∨ r = 20) :
    (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
  have h132 : (b0_g_132 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_132; rw [gpr_set_ne hr (ne_19_20 hout (by decide))]
  have h133 : (b0_g_133 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_133; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h132]
  have h134 : (b0_g_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_134; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h133]
  have h135 : (b0_g_135 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_135; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h134]
  have h136 : (b0_g_136 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_136; rw [gpr_set_ne hr (by change r ≠ 1; exact ne_19_20 hout (by decide)), h135]
  have h137 : (b0_g_137 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_137; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h136]
  have h138 : (b0_g_138 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_138; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h137]
  have h139 : (b0_g_139 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_139; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h138]
  have h140 : (b0_g_140 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_140; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h139]
  have h141 : (b0_g_141 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_141; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h140]
  have h142 : (b0_g_142 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_142; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h141]
  have h143 : (b0_g_143 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_143; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_19_20 hout (by decide)), h142]
  have h144 : (b0_g_144 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_144; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h143]
  have h145 : (b0_g_145 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_145; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h144]
  have h146 : (b0_g_146 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_146; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h145]
  have h147 : (b0_g_147 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_147; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h146]
  have h148 : (b0_g_148 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_148; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h147]
  have h149 : (b0_g_149 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_149; rw [gpr_set_ne hr (by change r ≠ 16; exact ne_19_20 hout (by decide)), h148]
  have h150 : (b0_g_150 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_150; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h149]
  have h151 : (b0_g_151 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_151; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h150]
  have h152 : (b0_g_152 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_152; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h151]
  have h153 : (b0_g_153 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_153; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h152]
  have h154 : (b0_g_154 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_154; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_19_20 hout (by decide)), h153]
  have h155 : (b0_g_155 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_155; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h154]
  have h156 : (b0_g_156 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_156; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h155]
  have h157 : (b0_g_157 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_157; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h156]
  have h158 : (b0_g_158 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_158; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h157]
  have h159 : (b0_g_159 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_159; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h158]
  have h160 : (b0_g_160 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_160; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h159]
  have h161 : (b0_g_161 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_161; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h160]
  have h162 : (b0_g_162 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_162; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h161]
  have h163 : (b0_g_163 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_163; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h162]
  have h164 : (b0_g_164 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_164; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h163]
  have h165 : (b0_g_165 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_165; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h164]
  have h166 : (b0_g_166 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_166; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h165]
  have h167 : (b0_g_167 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_167; rw [gpr_set_ne hr (by change r ≠ 5; exact ne_19_20 hout (by decide)), h166]
  have h168 : (b0_g_168 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_168; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h167]
  have h169 : (b0_g_169 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_169; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h168]
  have h170 : (b0_g_170 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_170; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h169]
  have h171 : (b0_g_171 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_171; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h170]
  have h172 : (b0_g_172 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_172; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h171]
  have h173 : (b0_g_173 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_173; rw [gpr_set_ne hr (by change r ≠ 10; exact ne_19_20 hout (by decide)), h172]
  have h174 : (b0_g_174 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_174; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h173]
  have h175 : (b0_g_175 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_175; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h174]
  have h176 : (b0_g_176 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_176; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h175]
  have h177 : (b0_g_177 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_177; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_19_20 hout (by decide)), h176]
  have h178 : (b0_g_178 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_178; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h177]
  have h179 : (b0_g_179 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_179; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h178]
  have h180 : (b0_g_180 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_180; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h179]
  have h181 : (b0_g_181 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_181; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h180]
  have h182 : (b0_g_182 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_182; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_19_20 hout (by decide)), h181]
  have h183 : (b0_g_183 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_183; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h182]
  have h184 : (b0_g_184 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_184; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_19_20 hout (by decide)), h183]
  have h185 : (b0_g_185 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_185; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h184]
  have h186 : (b0_g_186 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_186; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h185]
  have h187 : (b0_g_187 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_187; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h186]
  have h188 : (b0_g_188 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_188; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_19_20 hout (by decide)), h187]
  have h189 : (b0_g_189 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_189; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h188]
  have h190 : (b0_g_190 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_190; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_19_20 hout (by decide)), h189]
  have h191 : (b0_g_191 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_191; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_19_20 hout (by decide)), h190]
  have h192 : (b0_g_192 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_192; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h191]
  have h193 : (b0_g_193 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_193; rw [gpr_set_ne hr (by change r ≠ 15; exact ne_19_20 hout (by decide)), h192]
  have h194 : (b0_g_194 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_194; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h193]
  have h195 : (b0_g_195 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_195; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h194]
  have h196 : (b0_g_196 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_196; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h195]
  have h197 : (b0_g_197 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_197; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h196]
  have h198 : (b0_g_198 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_198; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h197]
  have h199 : (b0_g_199 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_199; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h198]
  have h200 : (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_131 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_200; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h199]
  exact h200
private theorem g_preserve_200_268_1920 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 19 ∨ r = 20) :
    (b0_g_268 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
  have h201 : (b0_g_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_201; rw [gpr_set_ne hr (by change r ≠ 16; exact ne_19_20 hout (by decide))]
  have h202 : (b0_g_202 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_202; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h201]
  have h203 : (b0_g_203 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_203; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_19_20 hout (by decide)), h202]
  have h204 : (b0_g_204 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_204; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h203]
  have h205 : (b0_g_205 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_205; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h204]
  have h206 : (b0_g_206 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_206; rw [gpr_set_ne hr (by change r ≠ 15; exact ne_19_20 hout (by decide)), h205]
  have h207 : (b0_g_207 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_207; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h206]
  have h208 : (b0_g_208 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_208; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h207]
  have h209 : (b0_g_209 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_209; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_19_20 hout (by decide)), h208]
  have h210 : (b0_g_210 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_210; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h209]
  have h211 : (b0_g_211 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_211; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h210]
  have h212 : (b0_g_212 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_212; rw [gpr_set_ne hr (by change r ≠ 17; exact ne_19_20 hout (by decide)), h211]
  have h213 : (b0_g_213 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_213; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_19_20 hout (by decide)), h212]
  have h214 : (b0_g_214 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_214; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h213]
  have h215 : (b0_g_215 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_215; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h214]
  have h216 : (b0_g_216 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_216; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h215]
  have h217 : (b0_g_217 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_217; rw [gpr_set_ne hr (by change r ≠ 10; exact ne_19_20 hout (by decide)), h216]
  have h218 : (b0_g_218 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_218; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h217]
  have h219 : (b0_g_219 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_219; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h218]
  have h220 : (b0_g_220 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_220; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_19_20 hout (by decide)), h219]
  have h221 : (b0_g_221 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_221; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h220]
  have h222 : (b0_g_222 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_222; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h221]
  have h223 : (b0_g_223 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_223; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h222]
  have h224 : (b0_g_224 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_224; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h223]
  have h225 : (b0_g_225 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_225; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h224]
  have h226 : (b0_g_226 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_226; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h225]
  have h227 : (b0_g_227 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_227; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h226]
  have h228 : (b0_g_228 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_228; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_19_20 hout (by decide)), h227]
  have h229 : (b0_g_229 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_229; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h228]
  have h230 : (b0_g_230 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_230; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h229]
  have h231 : (b0_g_231 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_231; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h230]
  have h232 : (b0_g_232 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_232; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h231]
  have h233 : (b0_g_233 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_233; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_19_20 hout (by decide)), h232]
  have h234 : (b0_g_234 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_234; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h233]
  have h235 : (b0_g_235 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_235; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h234]
  have h236 : (b0_g_236 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_236; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h235]
  have h237 : (b0_g_237 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_237; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h236]
  have h238 : (b0_g_238 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_238; rw [gpr_set_ne hr (by change r ≠ 14; exact ne_19_20 hout (by decide)), h237]
  have h239 : (b0_g_239 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_239; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h238]
  have h240 : (b0_g_240 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_240; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h239]
  have h241 : (b0_g_241 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_241; rw [gpr_set_ne hr (by change r ≠ 11; exact ne_19_20 hout (by decide)), h240]
  have h242 : (b0_g_242 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_242; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_19_20 hout (by decide)), h241]
  have h243 : (b0_g_243 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_243; rw [gpr_set_ne hr (by change r ≠ 10; exact ne_19_20 hout (by decide)), h242]
  have h244 : (b0_g_244 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_244; rw [gpr_set_ne hr (by change r ≠ 12; exact ne_19_20 hout (by decide)), h243]
  have h245 : (b0_g_245 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_245; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h244]
  have h246 : (b0_g_246 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_246; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h245]
  have h247 : (b0_g_247 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_247; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h246]
  have h248 : (b0_g_248 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_248; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h247]
  have h249 : (b0_g_249 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_249; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_19_20 hout (by decide)), h248]
  have h250 : (b0_g_250 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_250; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h249]
  have h251 : (b0_g_251 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_251; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h250]
  have h252 : (b0_g_252 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_252; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h251]
  have h253 : (b0_g_253 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_253; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h252]
  have h254 : (b0_g_254 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_254; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_19_20 hout (by decide)), h253]
  have h255 : (b0_g_255 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_255; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h254]
  have h256 : (b0_g_256 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_256; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h255]
  have h257 : (b0_g_257 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_257; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h256]
  have h258 : (b0_g_258 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_258; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h257]
  have h259 : (b0_g_259 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_259; rw [gpr_set_ne hr (by change r ≠ 13; exact ne_19_20 hout (by decide)), h258]
  have h260 : (b0_g_260 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_260; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h259]
  have h261 : (b0_g_261 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_261; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), h260]
  have h262 : (b0_g_262 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_262; rw [gpr_set_ne hr (by change r ≠ 8; exact ne_19_20 hout (by decide)), h261]
  have h263 : (b0_g_263 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_263; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_19_20 hout (by decide)), h262]
  have h265 : (b0_g_265 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_265; rw [gpr_set_ne hr (by change r ≠ 8; exact ne_19_20 hout (by decide)), h263]
  have h266 : (b0_g_266 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_266; rw [gpr_set_ne hr (by change r ≠ 9; exact ne_19_20 hout (by decide)), h265]
  have h268 : (b0_g_268 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = (b0_g_200 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr := by
    unfold b0_g_268; rw [gpr_set_ne hr (ne_19_20 hout (by decide)), gpr_set_ne hr (ne_19_20 hout (by decide)), h266]
  exact h268

private theorem g_untouched_x0_x25_30 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (r : Nat) (hr : r < 31) (hout : r = 0 ∨ 25 ≤ r) :
    (b0_g_263 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr ∧
    (b0_g_266 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr ∧
    (b0_g_268 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
  have h1 := g_preserve_0_67 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 r hr hout
  have h2 := (g_preserve_67_134 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 r hr hout).trans h1
  have h3 := (g_preserve_134_201 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 r hr hout).trans h2
  have h4 := (g_preserve_201_263 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 r hr hout).trans h3
  have h5 := (g_preserve_263_266 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 r hr hout).trans h4
  have h6 := (g_preserve_266_268 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 r hr hout).trans h5
  exact ⟨h4, h5, h6⟩

private theorem g_callee_restored (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 : BitVec 64)
    (h109 : lo_109 = g[22]'(by decide) ∧ hi_109 = g[21]'(by decide))
    (h130 : lo_130 = g[20]'(by decide) ∧ hi_130 = g[19]'(by decide))
    (h267 : lo_267 = g[24]'(by decide) ∧ hi_267 = g[23]'(by decide)) :
    ∀ (r : Nat) (hr : r < 31), 19 ≤ r → (b0_g_268 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267)[r]'hr = g[r]'hr := by
  intro r hr h19
  by_cases h25 : 25 ≤ r
  · exact (g_untouched_x0_x25_30 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 r hr (Or.inr h25)).2.2
  · have hcases := cases_19_24 h19 h25
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [g_preserve_200_268_1920 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 19 hr (Or.inl rfl),
          g_preserve_131_200_1920 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 19 hr (Or.inl rfl),
          b0_g_131, gpr_set_eq hr, h130.2]
    · rw [g_preserve_200_268_1920 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 20 hr (Or.inr rfl),
          g_preserve_131_200_1920 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 20 hr (Or.inr rfl),
          b0_g_131, gpr_set_ne hr (by decide), gpr_set_eq hr, h130.1]
    · rw [g_preserve_180_268_2122 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 21 hr (Or.inl rfl),
          g_preserve_110_180_2122 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 21 hr (Or.inl rfl),
          b0_g_110, gpr_set_eq hr, h109.2]
    · rw [g_preserve_180_268_2122 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 22 hr (Or.inr rfl),
          g_preserve_110_180_2122 base g sp fl V lo_1 hi_1 lo_3 hi_3 lo_5 hi_5 lo_6 hi_6 lo_109 hi_109 lo_130 hi_130 lo_267 hi_267 22 hr (Or.inr rfl),
          b0_g_110, gpr_set_ne hr (by decide), gpr_set_eq hr, h109.1]
    · unfold b0_g_268; rw [gpr_set_eq hr, h267.2]
    · unfold b0_g_268; rw [gpr_set_ne hr (by decide), gpr_set_eq hr, h267.1]

/-! ## Phase 0..4 Symbolic Evaluation (`b0_g_0..220` -> `MulMath.mulP4`) -/

/-! ## Phase 5: Two `CondSubN` passes (`b0_g_220..266` -> `csRes (csRes t)`) -/

private theorem eval_p5a (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (lo109 hi109 lo130 hi130 lo267 hi267 : BitVec 64) (t : Limbs4)
    (ht0 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = t.d0)
    (ht1 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = t.d1)
    (ht2 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = t.d2)
    (ht3 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = t.d3)
    (hc0 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0)
    (h16_0 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = 0x0000000000005FC5#64) :
    let g244 := (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)
    let u := csRes t
    g244[11]'(by decide) = u.d0 ∧ g244[9]'(by decide) = u.d1 ∧ g244[10]'(by decide) = u.d2 ∧ g244[12]'(by decide) = u.d3 ∧
    g244[8]'(by decide) = scC0 ∧ g244[16]'(by decide) = scC1 + 1#64 := by
  have h221_13 : (b0_g_221 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = csU0 t := by
    unfold b0_g_221; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 11#5 8#5 13#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [ht0, hc0]; rfl
  have h221_c : Sail.BitVec.extractLsb (b0_fl_221 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = (if csB0 t then 1#1 else 0#1) := by
    unfold b0_fl_221; refine (addsShiftG_val_c _ 11#5 8#5 13#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [ht0, hc0]; simp [addCarry64, csB0]
  have h221_16 : (b0_g_221 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = 0x0000000000005FC5#64 := by unfold b0_g_221; rw [gpr_set_ne (by decide) (by decide), h16_0]
  have h222_16 : (b0_g_222 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = 0x0000000050B75FC5#64 := by
    unfold b0_g_222; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 1#2 20663#16 16#5 (by decide) _ h221_16).trans (by decide +kernel))
  have h223_14 : (b0_g_223 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB0 t) := by
    unfold b0_g_223; refine (gpr_set_eq (by decide)).trans ((sbcG_xzr_xzr _ _ 14#5).trans ?_); rw [h221_c]; cases csB0 t <;> decide
  have h223_16 : (b0_g_223 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = 0x0000000050B75FC5#64 := by unfold b0_g_223; rw [gpr_set_ne (by decide) (by decide), h222_16]
  have h224_16 : (b0_g_224 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = 0x0000231950B75FC5#64 := by
    unfold b0_g_224; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 2#2 8985#16 16#5 (by decide) _ h223_16).trans (by decide +kernel))
  have h224_14 : (b0_g_224 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB0 t) := by unfold b0_g_224; rw [gpr_set_ne (by decide) (by decide), h223_14]
  have h225_14 : (b0_g_225 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB0 t) := by
    unfold b0_g_225; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 14#5 14#5 (by decide) _ (csB0 t) h224_14)
  have h225_16 : (b0_g_225 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = 0x0000231950B75FC5#64 := by unfold b0_g_225; rw [gpr_set_ne (by decide) (by decide), h224_16]
  have h226_16 : (b0_g_226 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = scC1 + 1#64 := by
    unfold b0_g_226; exact (gpr_set_eq (by decide)).trans ((movkG_eq _ 3#2 17745#16 16#5 (by decide) _ h225_16).trans (by decide +kernel))
  have h226_14 : (b0_g_226 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB0 t) := by unfold b0_g_226; rw [gpr_set_ne (by decide) (by decide), h225_14]
  have h226_9  : (b0_g_226 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide)  = t.d1 := by unfold b0_g_226; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_225; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_224; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_223; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_222; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_221; rw [gpr_set_ne (by decide) (by decide)]; exact ht1
  have h227_15 : (b0_g_227 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = t.d1 + carryFlag (csB0 t) := by
    unfold b0_g_227; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 14#5 9#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h226_14, h226_9, BitVec.add_comm]
  have h227_c : Sail.BitVec.extractLsb (b0_fl_227 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 t.d1 (carryFlag (csB0 t)) := by
    unfold b0_fl_227; refine (addsShiftG_val_c _ 14#5 9#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h226_14, h226_9]; unfold addCarry64; simp only [Nat.add_comm]
  have h227_14 : (b0_g_227 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB0 t) := by unfold b0_g_227; rw [gpr_set_ne (by decide) (by decide), h226_14]
  have h228_14 : (b0_g_228 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (if addCarry64 t.d1 (carryFlag (csB0 t)) = 1#1 then carryFlag (csB0 t) + 1#64 else carryFlag (csB0 t)) := by
    unfold b0_g_228; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 14#5 14#5 (by decide)).trans ?_); rw [h227_c]; simp only [BitVec.toNat_ofNat]; rw [h227_14]
  have h228_15 : (b0_g_228 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = t.d1 + carryFlag (csB0 t) := by unfold b0_g_228; rw [gpr_set_ne (by decide) (by decide), h227_15]
  have h228_16 : (b0_g_228 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = scC1 + 1#64 := by unfold b0_g_228; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_227; rw [gpr_set_ne (by decide) (by decide)]; exact h226_16
  have h229_15 : (b0_g_229 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = csU1 t := by
    unfold b0_g_229; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 15#5 16#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h228_15, h228_16]; rfl
  have h229_c : Sail.BitVec.extractLsb (b0_fl_229 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 (t.d1 + carryFlag (csB0 t)) (scC1 + 1#64) := by
    unfold b0_fl_229; refine (addsShiftG_val_c _ 15#5 16#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h228_15, h228_16]
  have h229_14 : (b0_g_229 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (if addCarry64 t.d1 (carryFlag (csB0 t)) = 1#1 then carryFlag (csB0 t) + 1#64 else carryFlag (csB0 t)) := by unfold b0_g_229; rw [gpr_set_ne (by decide) (by decide), h228_14]
  have h230_14 : (b0_g_230 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB1 t) := by
    unfold b0_g_230; refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 14#5 14#5 (by decide)).trans ?_); rw [h229_c]; simp only [BitVec.toNat_ofNat]; rw [h229_14]
    exact carryPropStep t.d1 scC1 (by decide +kernel) (csB0 t)
  have h231_14 : (b0_g_231 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB1 t) := by
    unfold b0_g_231; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 14#5 14#5 (by decide) _ (csB1 t) h230_14)
  have h231_10 : (b0_g_231 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = t.d2 := by unfold b0_g_231; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_230; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_229; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_228; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_227; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_226; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_225; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_224; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_223; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_222; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_221; rw [gpr_set_ne (by decide) (by decide)]; exact ht2
  have h232_17 : (b0_g_232 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = t.d2 + carryFlag (csB1 t) := by
    unfold b0_g_232; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 10#5 14#5 17#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h231_10, h231_14]
  have h232_c : Sail.BitVec.extractLsb (b0_fl_232 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 t.d2 (carryFlag (csB1 t)) := by
    unfold b0_fl_232; refine (addsShiftG_val_c _ 10#5 14#5 17#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h231_10, h231_14]
  have h232_14 : (b0_g_232 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB1 t) := by unfold b0_g_232; rw [gpr_set_ne (by decide) (by decide), h231_14]
  have h233_14 : (b0_g_233 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (if addCarry64 t.d2 (carryFlag (csB1 t)) = 1#1 then carryFlag (csB1 t) + 1#64 else carryFlag (csB1 t)) := by
    unfold b0_g_233; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 14#5 14#5 (by decide)).trans ?_); rw [h232_c]; simp only [BitVec.toNat_ofNat]; rw [h232_14]
  have h233_17 : (b0_g_233 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = t.d2 + carryFlag (csB1 t) := by unfold b0_g_233; rw [gpr_set_ne (by decide) (by decide), h232_17]
  have h234_17 : (b0_g_234 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = csU2 t := by
    unfold b0_g_234; refine (gpr_set_eq (by decide)).trans ((addsImmG_val_c _ _ _ _ 17#5 17#5 2#12 (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h233_17]; rfl
  have h234_c : Sail.BitVec.extractLsb (b0_fl_234 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 (t.d2 + carryFlag (csB1 t)) (scC2 + 1#64) := by
    unfold b0_fl_234; refine (addsImmG_val_c _ _ _ _ 17#5 17#5 2#12 (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h233_17]; rfl
  have h234_14 : (b0_g_234 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (if addCarry64 t.d2 (carryFlag (csB1 t)) = 1#1 then carryFlag (csB1 t) + 1#64 else carryFlag (csB1 t)) := by unfold b0_g_234; rw [gpr_set_ne (by decide) (by decide), h233_14]
  have h235_14 : (b0_g_235 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB2 t) := by
    unfold b0_g_235; refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 14#5 14#5 (by decide)).trans ?_); rw [h234_c]; simp only [BitVec.toNat_ofNat]; rw [h234_14]
    exact carryPropStep t.d2 scC2 (by decide +kernel) (csB1 t)
  have h236_14 : (b0_g_236 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB2 t) := by
    unfold b0_g_236; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 14#5 14#5 (by decide) _ (csB2 t) h235_14)
  have h236_12 : (b0_g_236 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = t.d3 := by unfold b0_g_236; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_235; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_234; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_233; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_232; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_231; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_230; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_229; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_228; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_227; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_226; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_225; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_224; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_223; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_222; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_221; rw [gpr_set_ne (by decide) (by decide)]; exact ht3
  have h237_18 : (b0_g_237 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = t.d3 + carryFlag (csB2 t) := by
    unfold b0_g_237; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 12#5 14#5 18#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h236_12, h236_14]
  have h237_c : Sail.BitVec.extractLsb (b0_fl_237 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 t.d3 (carryFlag (csB2 t)) := by
    unfold b0_fl_237; refine (addsShiftG_val_c _ 12#5 14#5 18#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h236_12, h236_14]
  have h237_14 : (b0_g_237 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = carryFlag (csB2 t) := by unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide), h236_14]
  have h238_14 : (b0_g_238 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (if addCarry64 t.d3 (carryFlag (csB2 t)) = 1#1 then carryFlag (csB2 t) + 1#64 else carryFlag (csB2 t)) := by
    unfold b0_g_238; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 14#5 14#5 (by decide)).trans ?_); rw [h237_c]; simp only [BitVec.toNat_ofNat]; rw [h237_14]
  have h238_18 : (b0_g_238 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = t.d3 + carryFlag (csB2 t) := by unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide), h237_18]
  have h239_18 : (b0_g_239 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = csU3 t := by
    unfold b0_g_239; refine (gpr_set_eq (by decide)).trans ((addsImmG_val_c _ _ _ _ 18#5 18#5 1#12 (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h238_18]; rfl
  have h239_c : Sail.BitVec.extractLsb (b0_fl_239 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 (t.d3 + carryFlag (csB2 t)) (0#64 + 1#64) := by
    unfold b0_fl_239; refine (addsImmG_val_c _ _ _ _ 18#5 18#5 1#12 (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h238_18]; rfl
  have h239_14 : (b0_g_239 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (if addCarry64 t.d3 (carryFlag (csB2 t)) = 1#1 then carryFlag (csB2 t) + 1#64 else carryFlag (csB2 t)) := by unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide), h238_14]
  have h240_n : Sail.BitVec.extractLsb (b0_fl_240 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 3 3 = (if csB3 t then 0#1 else 1#1) := by
    unfold b0_fl_240
    have hv : (if Sail.BitVec.extractLsb (b0_fl_239 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = 1#1
        then (b0_g_239 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[(14#5 : BitVec 5).toNat]
        else (b0_g_239 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[(14#5 : BitVec 5).toNat] - 1#64) = carryFlag (csB3 t) := by
      rw [h239_c]; simp only [BitVec.toNat_ofNat]; rw [h239_14]
      exact carryPropStep t.d3 0#64 (by decide +kernel) (csB2 t)
    exact (sbcsG_xn_xzr_n_flag _ _ 14#5 31#5 (by decide) (csB3 t) hv).2
  have h239_11 : (b0_g_239 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = t.d0 := by unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_236; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_235; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_234; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_233; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_232; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_231; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_230; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_229; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_228; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_227; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_226; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_225; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_224; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_223; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_222; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_221; rw [gpr_set_ne (by decide) (by decide)]; exact ht0
  have h239_13 : (b0_g_239 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = csU0 t := by unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_236; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_235; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_234; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_233; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_232; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_231; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_230; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_229; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_228; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_227; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_226; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_225; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_224; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_223; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_222; rw [gpr_set_ne (by decide) (by decide)]; exact h221_13
  have h241_11 : (b0_g_241 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (csRes t).d0 := by
    unfold b0_g_241; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 11#5 13#5 11#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; unfold b0_g_240; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h240_n, h239_11, h239_13]; unfold csRes; cases csB3 t <;> rfl
  have h241_9  : (b0_g_241 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide)  = t.d1 := by unfold b0_g_241; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_240; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_236; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_235; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_234; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_233; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_232; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_231; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_230; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_229; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_228; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_227; rw [gpr_set_ne (by decide) (by decide)]; exact h226_9
  have h241_15 : (b0_g_241 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = csU1 t := by unfold b0_g_241; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_240; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_236; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_235; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_234; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_233; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_232; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_231; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_230; rw [gpr_set_ne (by decide) (by decide)]; exact h229_15
  have h242_9  : (b0_g_242 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide)  = (csRes t).d1 := by
    unfold b0_g_242; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 9#5 15#5 9#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h240_n, h241_9, h241_15]; unfold csRes; cases csB3 t <;> rfl
  have h242_10 : (b0_g_242 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = t.d2 := by unfold b0_g_242; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_241; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_240; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_236; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_235; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_234; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_233; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_232; rw [gpr_set_ne (by decide) (by decide)]; exact h231_10
  have h242_17 : (b0_g_242 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = csU2 t := by unfold b0_g_242; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_241; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_240; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_236; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_235; rw [gpr_set_ne (by decide) (by decide)]; exact h234_17
  have h243_10 : (b0_g_243 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (csRes t).d2 := by
    unfold b0_g_243; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 10#5 17#5 10#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h240_n, h242_10, h242_17]; unfold csRes; cases csB3 t <;> rfl
  have h243_12 : (b0_g_243 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = t.d3 := by unfold b0_g_243; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_242; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_241; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_240; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide)]; exact h236_12
  have h243_18 : (b0_g_243 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = csU3 t := by unfold b0_g_243; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_242; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_241; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_240; rw [gpr_set_ne (by decide) (by decide)]; exact h239_18
  have h244_12 : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (csRes t).d3 := by
    unfold b0_g_244; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 12#5 18#5 12#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h240_n, h243_12, h243_18]; unfold csRes; cases csB3 t <;> rfl
  have h244_11 : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (csRes t).d0 := by unfold b0_g_244; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_243; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_242; rw [gpr_set_ne (by decide) (by decide)]; exact h241_11
  have h244_9  : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide)  = (csRes t).d1 := by unfold b0_g_244; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_243; rw [gpr_set_ne (by decide) (by decide)]; exact h242_9
  have h244_10 : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (csRes t).d2 := by unfold b0_g_244; rw [gpr_set_ne (by decide) (by decide)]; exact h243_10
  have h244_8  : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide)  = scC0 := by unfold b0_g_244; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_243; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_242; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_241; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_240; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_236; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_235; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_234; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_233; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_232; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_231; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_230; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_229; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_228; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_227; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_226; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_225; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_224; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_223; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_222; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_221; rw [gpr_set_ne (by decide) (by decide)]; exact hc0
  have h244_16 : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = scC1 + 1#64 := by unfold b0_g_244; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_243; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_242; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_241; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_240; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_239; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_238; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_237; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_236; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_235; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_234; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_233; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_232; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_231; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_230; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_229; rw [gpr_set_ne (by decide) (by decide)]; exact h228_16
  exact ⟨h244_11, h244_9, h244_10, h244_12, h244_8, h244_16⟩

private theorem eval_p5b (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (lo109 hi109 lo130 hi130 lo267 hi267 : BitVec 64) (u : Limbs4)
    (hu0 : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = u.d0)
    (hu1 : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = u.d1)
    (hu2 : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = u.d2)
    (hu3 : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = u.d3)
    (hc0 : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0)
    (hc1p : (b0_g_244 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = scC1 + 1#64) :
    let g263 := (b0_g_263 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)
    let g266 := (b0_g_266 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)
    let res := csRes u
    g263[8]'(by decide) = res.d0 ∧ g263[9]'(by decide) = res.d1 ∧ g266[8]'(by decide) = res.d2 ∧ g266[9]'(by decide) = res.d3 := by
  have h245_8 : (b0_g_245 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = csU0 u := by
    unfold b0_g_245; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 11#5 8#5 8#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hu0, hc0]; rfl
  have h245_c : Sail.BitVec.extractLsb (b0_fl_245 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = (if csB0 u then 1#1 else 0#1) := by
    unfold b0_fl_245; refine (addsShiftG_val_c _ 11#5 8#5 8#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hu0, hc0]; simp [addCarry64, csB0]
  have h246_13 : (b0_g_246 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = carryFlag (csB0 u) := by
    unfold b0_g_246; refine (gpr_set_eq (by decide)).trans ((sbcG_xzr_xzr _ _ 13#5).trans ?_); rw [h245_c]; cases csB0 u <;> decide
  have h247_13 : (b0_g_247 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = carryFlag (csB0 u) := by
    unfold b0_g_247; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 13#5 13#5 (by decide) _ (csB0 u) h246_13)
  have h247_9 : (b0_g_247 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = u.d1 := by unfold b0_g_247; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_246; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_245; rw [gpr_set_ne (by decide) (by decide)]; exact hu1
  have h248_14 : (b0_g_248 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = u.d1 + carryFlag (csB0 u) := by
    unfold b0_g_248; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 9#5 13#5 14#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h247_9, h247_13]
  have h248_c : Sail.BitVec.extractLsb (b0_fl_248 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 u.d1 (carryFlag (csB0 u)) := by
    unfold b0_fl_248; refine (addsShiftG_val_c _ 9#5 13#5 14#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h247_9, h247_13]
  have h248_13 : (b0_g_248 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = carryFlag (csB0 u) := by unfold b0_g_248; rw [gpr_set_ne (by decide) (by decide), h247_13]
  have h249_13 : (b0_g_249 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (if addCarry64 u.d1 (carryFlag (csB0 u)) = 1#1 then carryFlag (csB0 u) + 1#64 else carryFlag (csB0 u)) := by
    unfold b0_g_249; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 13#5 13#5 (by decide)).trans ?_); rw [h248_c]; simp only [BitVec.toNat_ofNat]; rw [h248_13]
  have h249_14 : (b0_g_249 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = u.d1 + carryFlag (csB0 u) := by unfold b0_g_249; rw [gpr_set_ne (by decide) (by decide), h248_14]
  have h249_16 : (b0_g_249 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = scC1 + 1#64 := by unfold b0_g_249; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_248; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_247; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_246; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_245; rw [gpr_set_ne (by decide) (by decide)]; exact hc1p
  have h250_14 : (b0_g_250 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = csU1 u := by
    unfold b0_g_250; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 14#5 16#5 14#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h249_14, h249_16]; rfl
  have h250_c : Sail.BitVec.extractLsb (b0_fl_250 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 (u.d1 + carryFlag (csB0 u)) (scC1 + 1#64) := by
    unfold b0_fl_250; refine (addsShiftG_val_c _ 14#5 16#5 14#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h249_14, h249_16]
  have h250_13 : (b0_g_250 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (if addCarry64 u.d1 (carryFlag (csB0 u)) = 1#1 then carryFlag (csB0 u) + 1#64 else carryFlag (csB0 u)) := by unfold b0_g_250; rw [gpr_set_ne (by decide) (by decide), h249_13]
  have h251_13 : (b0_g_251 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = carryFlag (csB1 u) := by
    unfold b0_g_251; refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 13#5 13#5 (by decide)).trans ?_); rw [h250_c]; simp only [BitVec.toNat_ofNat]; rw [h250_13]
    exact carryPropStep u.d1 scC1 (by decide +kernel) (csB0 u)
  have h252_13 : (b0_g_252 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = carryFlag (csB1 u) := by
    unfold b0_g_252; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 13#5 13#5 (by decide) _ (csB1 u) h251_13)
  have h252_10 : (b0_g_252 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = u.d2 := by unfold b0_g_252; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_251; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_250; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_249; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_248; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_247; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_246; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_245; rw [gpr_set_ne (by decide) (by decide)]; exact hu2
  have h253_15 : (b0_g_253 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = u.d2 + carryFlag (csB1 u) := by
    unfold b0_g_253; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 10#5 13#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h252_10, h252_13]
  have h253_c : Sail.BitVec.extractLsb (b0_fl_253 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 u.d2 (carryFlag (csB1 u)) := by
    unfold b0_fl_253; refine (addsShiftG_val_c _ 10#5 13#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h252_10, h252_13]
  have h253_13 : (b0_g_253 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = carryFlag (csB1 u) := by unfold b0_g_253; rw [gpr_set_ne (by decide) (by decide), h252_13]
  have h254_13 : (b0_g_254 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (if addCarry64 u.d2 (carryFlag (csB1 u)) = 1#1 then carryFlag (csB1 u) + 1#64 else carryFlag (csB1 u)) := by
    unfold b0_g_254; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 13#5 13#5 (by decide)).trans ?_); rw [h253_c]; simp only [BitVec.toNat_ofNat]; rw [h253_13]
  have h254_15 : (b0_g_254 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = u.d2 + carryFlag (csB1 u) := by unfold b0_g_254; rw [gpr_set_ne (by decide) (by decide), h253_15]
  have h255_15 : (b0_g_255 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = csU2 u := by
    unfold b0_g_255; refine (gpr_set_eq (by decide)).trans ((addsImmG_val_c _ _ _ _ 15#5 15#5 2#12 (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h254_15]; rfl
  have h255_c : Sail.BitVec.extractLsb (b0_fl_255 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 (u.d2 + carryFlag (csB1 u)) (scC2 + 1#64) := by
    unfold b0_fl_255; refine (addsImmG_val_c _ _ _ _ 15#5 15#5 2#12 (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h254_15]; rfl
  have h255_13 : (b0_g_255 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (if addCarry64 u.d2 (carryFlag (csB1 u)) = 1#1 then carryFlag (csB1 u) + 1#64 else carryFlag (csB1 u)) := by unfold b0_g_255; rw [gpr_set_ne (by decide) (by decide), h254_13]
  have h256_13 : (b0_g_256 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = carryFlag (csB2 u) := by
    unfold b0_g_256; refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 13#5 13#5 (by decide)).trans ?_); rw [h255_c]; simp only [BitVec.toNat_ofNat]; rw [h255_13]
    exact carryPropStep u.d2 scC2 (by decide +kernel) (csB1 u)
  have h257_13 : (b0_g_257 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = carryFlag (csB2 u) := by
    unfold b0_g_257; exact (gpr_set_eq (by decide)).trans (sbfm63G_carryFlag _ 13#5 13#5 (by decide) _ (csB2 u) h256_13)
  have h257_12 : (b0_g_257 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = u.d3 := by unfold b0_g_257; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_256; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_255; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_254; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_253; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_252; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_251; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_250; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_249; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_248; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_247; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_246; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_245; rw [gpr_set_ne (by decide) (by decide)]; exact hu3
  have h258_16 : (b0_g_258 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = u.d3 + carryFlag (csB2 u) := by
    unfold b0_g_258; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 12#5 13#5 16#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h257_12, h257_13]
  have h258_c : Sail.BitVec.extractLsb (b0_fl_258 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 u.d3 (carryFlag (csB2 u)) := by
    unfold b0_fl_258; refine (addsShiftG_val_c _ 12#5 13#5 16#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h257_12, h257_13]
  have h258_13 : (b0_g_258 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = carryFlag (csB2 u) := by unfold b0_g_258; rw [gpr_set_ne (by decide) (by decide), h257_13]
  have h259_13 : (b0_g_259 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (if addCarry64 u.d3 (carryFlag (csB2 u)) = 1#1 then carryFlag (csB2 u) + 1#64 else carryFlag (csB2 u)) := by
    unfold b0_g_259; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 13#5 13#5 (by decide)).trans ?_); rw [h258_c]; simp only [BitVec.toNat_ofNat]; rw [h258_13]
  have h259_16 : (b0_g_259 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = u.d3 + carryFlag (csB2 u) := by unfold b0_g_259; rw [gpr_set_ne (by decide) (by decide), h258_16]
  have h260_16 : (b0_g_260 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = csU3 u := by
    unfold b0_g_260; refine (gpr_set_eq (by decide)).trans ((addsImmG_val_c _ _ _ _ 16#5 16#5 1#12 (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [h259_16]; rfl
  have h260_c : Sail.BitVec.extractLsb (b0_fl_260 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = addCarry64 (u.d3 + carryFlag (csB2 u)) (0#64 + 1#64) := by
    unfold b0_fl_260; refine (addsImmG_val_c _ _ _ _ 16#5 16#5 1#12 (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [h259_16]; rfl
  have h260_13 : (b0_g_260 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (if addCarry64 u.d3 (carryFlag (csB2 u)) = 1#1 then carryFlag (csB2 u) + 1#64 else carryFlag (csB2 u)) := by unfold b0_g_260; rw [gpr_set_ne (by decide) (by decide), h259_13]
  have h261_n : Sail.BitVec.extractLsb (b0_fl_261 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 3 3 = (if csB3 u then 0#1 else 1#1) := by
    unfold b0_fl_261
    have hv : (if Sail.BitVec.extractLsb (b0_fl_260 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = 1#1
        then (b0_g_260 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[(13#5 : BitVec 5).toNat]
        else (b0_g_260 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[(13#5 : BitVec 5).toNat] - 1#64) = carryFlag (csB3 u) := by
      rw [h260_c]; simp only [BitVec.toNat_ofNat]; rw [h260_13]
      exact carryPropStep u.d3 0#64 (by decide +kernel) (csB2 u)
    exact (sbcsG_xn_xzr_n_flag _ _ 13#5 31#5 (by decide) (csB3 u) hv).2
  have h260_11 : (b0_g_260 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = u.d0 := by unfold b0_g_260; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_259; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_258; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_257; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_256; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_255; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_254; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_253; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_252; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_251; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_250; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_249; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_248; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_247; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_246; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_245; rw [gpr_set_ne (by decide) (by decide)]; exact hu0
  have h260_8  : (b0_g_260 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide)  = csU0 u := by unfold b0_g_260; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_259; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_258; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_257; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_256; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_255; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_254; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_253; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_252; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_251; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_250; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_249; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_248; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_247; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_246; rw [gpr_set_ne (by decide) (by decide)]; exact h245_8
  have h262_8  : (b0_g_262 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide)  = (csRes u).d0 := by
    unfold b0_g_262; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 11#5 8#5 8#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; unfold b0_g_261; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h261_n, h260_11, h260_8]; unfold csRes; cases csB3 u <;> rfl
  have h262_9  : (b0_g_262 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide)  = u.d1 := by unfold b0_g_262; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_261; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_260; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_259; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_258; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_257; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_256; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_255; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_254; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_253; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_252; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_251; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_250; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_249; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_248; rw [gpr_set_ne (by decide) (by decide)]; exact h247_9
  have h262_14 : (b0_g_262 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = csU1 u := by unfold b0_g_262; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_261; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_260; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_259; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_258; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_257; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_256; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_255; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_254; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_253; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_252; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_251; rw [gpr_set_ne (by decide) (by decide)]; exact h250_14
  have h263_9  : (b0_g_263 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide)  = (csRes u).d1 := by
    unfold b0_g_263; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 9#5 14#5 9#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h261_n, h262_9, h262_14]; unfold csRes; cases csB3 u <;> rfl
  have h263_8  : (b0_g_263 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide)  = (csRes u).d0 := by unfold b0_g_263; rw [gpr_set_ne (by decide) (by decide), h262_8]
  have h263_10 : (b0_g_263 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = u.d2 := by unfold b0_g_263; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_262; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_261; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_260; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_259; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_258; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_257; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_256; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_255; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_254; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_253; rw [gpr_set_ne (by decide) (by decide)]; exact h252_10
  have h263_15 : (b0_g_263 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = csU2 u := by unfold b0_g_263; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_262; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_261; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_260; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_259; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_258; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_257; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_256; rw [gpr_set_ne (by decide) (by decide)]; exact h255_15
  have h265_8  : (b0_g_265 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide)  = (csRes u).d2 := by
    unfold b0_g_265; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 10#5 15#5 8#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h261_n, h263_10, h263_15]; unfold csRes; cases csB3 u <;> rfl
  have h265_12 : (b0_g_265 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = u.d3 := by unfold b0_g_265; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_263; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_262; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_261; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_260; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_259; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_258; rw [gpr_set_ne (by decide) (by decide)]; exact h257_12
  have h265_16 : (b0_g_265 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = csU3 u := by unfold b0_g_265; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_263; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_262; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_261; rw [gpr_set_ne (by decide) (by decide)]; exact h260_16
  have h266_9  : (b0_g_266 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide)  = (csRes u).d3 := by
    unfold b0_g_266; refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 12#5 16#5 9#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h261_n, h265_12, h265_16]; unfold csRes; cases csB3 u <;> rfl
  have h266_8  : (b0_g_266 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide)  = (csRes u).d2 := by unfold b0_g_266; rw [gpr_set_ne (by decide) (by decide), h265_8]
  exact ⟨h263_8, h263_9, h266_8, h266_9⟩

/-! ## Joined machine-to-spec contract for `ct_sc_mul` -/

/-- Joined contract for `ct_sc_mul` (`r = (a * b) mod scN`, aliasing-safe for `rPtr = aPtr = bPtr`):
takes any 4-limb inputs `a, b` (even unreduced) at `aPtr = x1, bPtr = x2`, a 48-byte aligned
callee-save stack frame `[sp - 48 .. sp - 1]` disjoint from `aPtr`, `bPtr`, `rPtr`, and writes
`scMul a b` to `rPtr = x0` while preserving `x19..x30` and `sp`. -/
private theorem bv64_add_sub48_48 (sp : BitVec 64) : sp + (-48#64) + 48#64 = sp := by bv_omega
private theorem bv64_add_sub48_16 (sp : BitVec 64) : sp + (-48#64) + 16#64 = sp + (-32#64) := by bv_omega
private theorem bv64_add_sub48_32 (sp : BitVec 64) : sp + (-48#64) + 32#64 = sp + (-16#64) := by bv_omega

private theorem disj_s2_s1 (sp : BitVec 64) : Disjoint64 (sp + (-16#64)) 16 (sp + (-32#64)) 16 := by
  intro j hj
  have h : (sp + (-32#64) + BitVec.ofNat 64 j - (sp + (-16#64))) = BitVec.ofNat 64 j + (-16#64) := by bv_omega
  rw [h]; bv_omega

private theorem disj_s1_s0 (sp : BitVec 64) : Disjoint64 (sp + (-32#64)) 16 (sp + (-48#64)) 16 := by
  intro j hj
  have h : (sp + (-48#64) + BitVec.ofNat 64 j - (sp + (-32#64))) = BitVec.ofNat 64 j + (-16#64) := by bv_omega
  rw [h]; bv_omega

private theorem disj_s2_s0 (sp : BitVec 64) : Disjoint64 (sp + (-16#64)) 16 (sp + (-48#64)) 16 := by
  intro j hj
  have h : (sp + (-48#64) + BitVec.ofNat 64 j - (sp + (-16#64))) = BitVec.ofNat 64 j + (-32#64) := by bv_omega
  rw [h]; bv_omega

theorem ct_sc_mul_contract (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base : BitVec 64) (hCode : Gen.CtScMulBlocks.CodeAt E base)
    (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes)
    (rPtr aPtr bPtr : BitVec 64) (a b : Limbs4)
    (hx0 : g[0]'(by decide) = rPtr) (hx1 : g[1]'(by decide) = aPtr) (hx2 : g[2]'(by decide) = bPtr)
    (hSpAl : (sp != ArmFull.Functions.Align_bits sp 16) = false)
    -- 48-byte callee-save stack frame `[sp - 48 .. sp - 1]`
    (hWrS0 : WriteOK E s₀ (sp + (-48#64)) 16)
    (hWrS1 : WriteNormalOK E s₀ (sp + (-32#64)) 16)
    (hWrS2 : WriteNormalOK E s₀ (sp + (-16#64)) 16)
    (hNormS0 : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp + (-48#64) + BitVec.ofNat 64 j))
    (hNormS1 : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp + (-32#64) + BitVec.ofNat 64 j))
    (hNormS2 : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp + (-16#64) + BitVec.ofNat 64 j))
    (hLowS0 : (sp + (-48#64)).toNat + 16 ≤ 2 ^ 55)
    (hLowS1 : (sp + (-32#64)).toNat + 16 ≤ 2 ^ 55)
    (hLowS2 : (sp + (-16#64)).toNat + 16 ≤ 2 ^ 55)
    -- Stack frame disjoint from inputs and output (inputs/output may alias freely!)
    (hDisjS0_b0 : Disjoint64 (sp + (-48#64)) 16 bPtr 16)
    (hDisjS0_a0 : Disjoint64 (sp + (-48#64)) 16 aPtr 16)
    (hDisjS1_a0 : Disjoint64 (sp + (-32#64)) 16 aPtr 16)
    (hDisjS0_b1 : Disjoint64 (sp + (-48#64)) 16 (bPtr + 16#64) 16)
    (hDisjS1_b1 : Disjoint64 (sp + (-32#64)) 16 (bPtr + 16#64) 16)
    (hDisjS2_b1 : Disjoint64 (sp + (-16#64)) 16 (bPtr + 16#64) 16)
    (hDisjS0_a1 : Disjoint64 (sp + (-48#64)) 16 (aPtr + 16#64) 16)
    (hDisjS1_a1 : Disjoint64 (sp + (-32#64)) 16 (aPtr + 16#64) 16)
    (hDisjS2_a1 : Disjoint64 (sp + (-16#64)) 16 (aPtr + 16#64) 16)
    (hDisjR0_s0 : Disjoint64 rPtr 16 (sp + (-48#64)) 16)
    (hDisjR1_s0 : Disjoint64 (rPtr + 16#64) 16 (sp + (-48#64)) 16)
    -- Input limbs
    (hReadBLo : ReadOK s₀ V bPtr 16 (pair16 b.d0 b.d1))
    (hReadBHi : ReadOK s₀ V (bPtr + 16#64) 16 (pair16 b.d2 b.d3))
    (hReadALo : ReadOK s₀ V aPtr 16 (pair16 a.d0 a.d1))
    (hReadAHi : ReadOK s₀ V (aPtr + 16#64) 16 (pair16 a.d2 a.d3))
    -- Output buffer
    (hWrRLo : WriteNormalOK E s₀ rPtr 16) (hAlRLo : Mem.Store.isAligned rPtr 8 = true)
    (hWrRHi : WriteNormalOK E s₀ (rPtr + 16#64) 16) (hAlRHi : Mem.Store.isAligned (rPtr + 16#64) 8 = true) :
    ∃ g' fl',
      (∀ (r : Nat) (hr : r < 31), 19 ≤ r → g'[r]'hr = g[r]'hr) ∧
      Contract E (pcAt base 0) (pcAt base 268)
        (atState s₀ g sp fl V)
        (atState s₀ g' sp fl'
          (patchLimbs4 (patchStack48 V sp (g[24]'(by decide)) (g[23]'(by decide)) (g[22]'(by decide)) (g[21]'(by decide)) (g[20]'(by decide)) (g[19]'(by decide))) rPtr (scMul a b))) := by
  let lo109 := g[22]'(by decide); let hi109 := g[21]'(by decide)
  let lo130 := g[20]'(by decide); let hi130 := g[19]'(by decide)
  let lo267 := g[24]'(by decide); let hi267 := g[23]'(by decide)
  have hsp1 : b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 = sp + (-48#64) := by unfold b0_sp_1; rw [stpPre_off_48]
  have hsp268 : b0_sp_268 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 = sp := by unfold b0_sp_268; rw [hsp1, ldpPost_off_48]; exact bv64_add_sub48_48 sp
  have ⟨hAl48, hAl48_st, _⟩ := align16_add_mul16 sp (-48#64) (by decide) hSpAl
  have ⟨_, _, hAl32_st⟩ := align16_add_mul16 sp (-32#64) (by decide) hSpAl
  have ⟨_, _, hAl16_st⟩ := align16_add_mul16 sp (-16#64) (by decide) hSpAl
  have hDisjS2_s1 := disj_s2_s1 sp
  have hDisjS1_s0 := disj_s1_s0 sp
  have hDisjS2_s0 := disj_s2_s0 sp
  -- Address equations
  have haddr_1 : baseOf g (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 2#5 + LoadStore.LdpOffset.offset ⟨1, 0, 13, 2, 12⟩ = bPtr := by
    rw [baseOf_gpr g _ 2#5 (by decide), ldpOff_0b]; simp only [BitVec.toNat_ofNat]; rw [hx2, BitVec.add_zero]
  have haddr_2 : baseOf ((b0_g_2 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)) (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 31#5 + LoadStore.StpOffset.offset ⟨1, 2, 21, 31, 22⟩ = sp + (-32#64) := by
    simp only [baseOf]; rw [hsp1, stpOff_16]; exact bv64_add_sub48_16 sp
  have haddr_3 : baseOf ((b0_g_2 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)) (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1#5 + LoadStore.LdpOffset.offset ⟨1, 0, 14, 1, 10⟩ = aPtr := by
    rw [baseOf_gpr _ _ 1#5 (by decide), ldpOff_0a]; simp only [BitVec.toNat_ofNat]
    unfold b0_g_2; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx1, BitVec.add_zero]
  have haddr_4 : baseOf ((b0_g_4 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)) (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 31#5 + LoadStore.StpOffset.offset ⟨1, 4, 19, 31, 20⟩ = sp + (-16#64) := by
    simp only [baseOf]; rw [hsp1, stpOff_32]; exact bv64_add_sub48_32 sp
  have haddr_5 : baseOf ((b0_g_4 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)) (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 2#5 + LoadStore.LdpOffset.offset ⟨1, 2, 8, 2, 9⟩ = bPtr + 16#64 := by
    rw [baseOf_gpr _ _ 2#5 (by decide), ldpOff_16b]; simp only [BitVec.toNat_ofNat]
    unfold b0_g_4; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide),
        b0_g_2, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx2]
  have haddr_6 : baseOf ((b0_g_6 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)) (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1#5 + LoadStore.LdpOffset.offset ⟨1, 2, 16, 1, 15⟩ = aPtr + 16#64 := by
    rw [baseOf_gpr _ _ 1#5 (by decide), ldpOff_16a]; simp only [BitVec.toNat_ofNat]
    unfold b0_g_6; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide),
        b0_g_4, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide),
        b0_g_2, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx1]
  have haddr_109 : baseOf ((b0_g_109 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)) (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 31#5 + LoadStore.LdpOffset.offset ⟨1, 2, 21, 31, 22⟩ = sp + (-32#64) := by
    simp only [baseOf]; rw [hsp1, ldpOff_16s]; exact bv64_add_sub48_16 sp
  have haddr_130 : baseOf ((b0_g_130 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)) (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 31#5 + LoadStore.LdpOffset.offset ⟨1, 4, 19, 31, 20⟩ = sp + (-16#64) := by
    simp only [baseOf]; rw [hsp1, ldpOff_32s]; exact bv64_add_sub48_32 sp
  obtain ⟨hx0_263, hx0_266, _⟩ := g_untouched_x0_x25_30 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 0 (by decide) (Or.inl rfl)
  have haddr_263 : baseOf ((b0_g_263 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)) (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 0#5 + LoadStore.StpOffset.offset ⟨1, 0, 9, 0, 8⟩ = rPtr := by
    rw [baseOf_gpr _ _ 0#5 (by decide), stpOff_0r]; simp only [BitVec.toNat_ofNat]; rw [hx0_263, hx0, BitVec.add_zero]
  have haddr_266 : baseOf ((b0_g_266 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)) (b0_sp_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 0#5 + LoadStore.StpOffset.offset ⟨1, 2, 9, 0, 8⟩ = rPtr + 16#64 := by
    rw [baseOf_gpr _ _ 0#5 (by decide), stpOff_16r]; simp only [BitVec.toNat_ofNat]; rw [hx0_266, hx0]
  -- Saved register values at steps 0, 2, 4
  have hg2_22 : (b0_g_2 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[22]'(by decide) = g[22]'(by decide) := by unfold b0_g_2; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
  have hg2_21 : (b0_g_2 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[21]'(by decide) = g[21]'(by decide) := by unfold b0_g_2; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
  have hg4_20 : (b0_g_4 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[20]'(by decide) = g[20]'(by decide) := by unfold b0_g_4; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_2, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
  have hg4_19 : (b0_g_4 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[19]'(by decide) = g[19]'(by decide) := by unfold b0_g_4; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), b0_g_2, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
  -- Simplify b0_V_1, b0_V_3, b0_V_5
  have hV1 : b0_V_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 = patch V (sp + (-48#64)) 16 (fun j => (KitStp.stpLE (g[24]'(by decide)) (g[23]'(by decide))).extractLsb' (8 * j) 8) := by
    unfold b0_V_1; rw [stpPre_off_48, storeData64_onGpr g 24#5 (by decide), storeData64_onGpr g 23#5 (by decide)]; rfl
  have hV3 : b0_V_3 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 = patch (b0_V_1 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) (sp + (-32#64)) 16 (fun j => (KitStp.stpLE (g[22]'(by decide)) (g[21]'(by decide))).extractLsb' (8 * j) 8) := by
    unfold b0_V_3; rw [haddr_2, storeData64_onGpr _ 22#5 (by decide), storeData64_onGpr _ 21#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; rw [hg2_22, hg2_21]
  have hV5 : b0_V_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 = patch (b0_V_3 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) (sp + (-16#64)) 16 (fun j => (KitStp.stpLE (g[20]'(by decide)) (g[19]'(by decide))).extractLsb' (8 * j) 8) := by
    unfold b0_V_5; rw [haddr_4, storeData64_onGpr _ 20#5 (by decide), storeData64_onGpr _ 19#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; rw [hg4_20, hg4_19]
  have hV5_stk : b0_V_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 = patchStack48 V sp (g[24]'(by decide)) (g[23]'(by decide)) (g[22]'(by decide)) (g[21]'(by decide)) (g[20]'(by decide)) (g[19]'(by decide)) := by
    rw [hV5, hV3, hV1]; rfl
  -- Output register values at steps 263, 266
  obtain ⟨ht0, ht1, ht2, ht3, hc0, h16_0⟩ := eval_p4 base g sp fl V a b lo109 hi109 lo130 hi130 lo267 hi267
  obtain ⟨hu0, hu1, hu2, hu3, hc0', hc1p⟩ := eval_p5a base g sp fl V a b lo109 hi109 lo130 hi130 lo267 hi267 _ ht0 ht1 ht2 ht3 hc0 h16_0
  obtain ⟨h263_8, h263_9, h266_8, h266_9⟩ := eval_p5b base g sp fl V a b lo109 hi109 lo130 hi130 lo267 hi267 _ hu0 hu1 hu2 hu3 hc0' hc1p
  have hmod_eq : csRes (csRes (mulP4 (mulP3 (mulP2 (mulP1 a b))))) = scMul a b := mulModel_eq_scMul a b
  rw [hmod_eq] at h263_8 h263_9 h266_8 h266_9
  have hV264 : b0_V_264 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 = patch (b0_V_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) rPtr 16 (fun j => (KitStp.stpLE (scMul a b).d0 (scMul a b).d1).extractLsb' (8 * j) 8) := by
    unfold b0_V_264; rw [haddr_263, storeData64_onGpr _ 8#5 (by decide), storeData64_onGpr _ 9#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; rw [h263_8, h263_9]
  have hV267 : b0_V_267 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 = patch (b0_V_264 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) (rPtr + 16#64) 16 (fun j => (KitStp.stpLE (scMul a b).d2 (scMul a b).d3).extractLsb' (8 * j) 8) := by
    unfold b0_V_267; rw [haddr_266, storeData64_onGpr _ 8#5 (by decide), storeData64_onGpr _ 9#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; rw [h266_8, h266_9]
  have hV267_fin : b0_V_267 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 =
      patchLimbs4 (patchStack48 V sp (g[24]'(by decide)) (g[23]'(by decide)) (g[22]'(by decide)) (g[21]'(by decide)) (g[20]'(by decide)) (g[19]'(by decide))) rPtr (scMul a b) := by
    rw [hV267, hV264, hV5_stk]; rfl
  -- Discharge Block0Ok
  have hOk : Block0Ok E s₀ base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 := {
    hSp_0 := hSpAl
    hWr_0 := by rw [stpPre_off_48]; exact hWrS0
    hAl_0 := by rw [stpPre_off_48]; exact hAl48_st
    hRead_1 := by rw [hV1, haddr_1]; exact readOK_patch_disjoint hReadBLo hDisjS0_b0
    hWr_2 := by rw [haddr_2]; exact hWrS1
    hAl_2 := by rw [haddr_2]; exact hAl32_st
    hSp_2 := fun _ => by rw [hsp1]; exact hAl48
    hRead_3 := by rw [hV3, hV1, haddr_3]; exact readOK_patch_disjoint (readOK_patch_disjoint hReadALo hDisjS0_a0) hDisjS1_a0
    hWr_4 := by rw [haddr_4]; exact hWrS2
    hAl_4 := by rw [haddr_4]; exact hAl16_st
    hSp_4 := fun _ => by rw [hsp1]; exact hAl48
    hRead_5 := by rw [hV5, hV3, hV1, haddr_5]; exact readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint hReadBHi hDisjS0_b1) hDisjS1_b1) hDisjS2_b1
    hRead_6 := by rw [hV5, hV3, hV1, haddr_6]; exact readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint hReadAHi hDisjS0_a1) hDisjS1_a1) hDisjS2_a1
    hRead_109 := by rw [hV5, hV3, haddr_109]; exact readOK_patch_disjoint (readOK_patch_stp16 hNormS1 hLowS1) hDisjS2_s1
    hSp_109 := fun _ => by rw [hsp1]; exact hAl48
    hRead_130 := by rw [hV5, haddr_130]; exact readOK_patch_stp16 hNormS2 hLowS2
    hSp_130 := fun _ => by rw [hsp1]; exact hAl48
    hWr_263 := by rw [haddr_263]; exact hWrRLo
    hAl_263 := by rw [haddr_263]; exact hAlRLo
    hWr_266 := by rw [haddr_266]; exact hWrRHi
    hAl_266 := by rw [haddr_266]; exact hAlRHi
    hSp_267 := by rw [hsp1]; exact hAl48
    hRead_267 := by
      rw [hV267, hV264, hV5, hV3, hV1, hsp1]
      exact readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_stp16 hNormS0 hLowS0) hDisjS1_s0) hDisjS2_s0) hDisjR0_s0) hDisjR1_s0
  }
  have hblk := block0 E good det s₀ base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 hCode hOk
  refine ⟨(b0_g_268 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267), none,
    g_callee_restored base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, ?_⟩
  unfold block0_out atSnap at hblk
  rw [hsp268, hV267_fin] at hblk
  exact hblk

/-- Full `ct_sc_mul` contract through `RET` (jumping to `retPC = g[30]`), ready for
direct composition via `OpStep.stepBlCall` in `ct_sc_sqr_n` and `ct_sc_inv`. -/
theorem ct_sc_mul_ret_contract (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base : BitVec 64) (hCode : Gen.CtScMulBlocks.CodeAt E base)
    (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes)
    (rPtr aPtr bPtr retPC : BitVec 64) (retW : BitVec 32) (a b : Limbs4)
    (hRetCode : E.code retPC retW) (hRetLow : retPC.toNat < 2 ^ 55)
    (hx0 : g[0]'(by decide) = rPtr) (hx1 : g[1]'(by decide) = aPtr) (hx2 : g[2]'(by decide) = bPtr)
    (hx30 : g[30]'(by decide) = retPC)
    (hSpAl : (sp != ArmFull.Functions.Align_bits sp 16) = false)
    (hWrS0 : WriteOK E s₀ (sp + (-48#64)) 16)
    (hWrS1 : WriteNormalOK E s₀ (sp + (-32#64)) 16)
    (hWrS2 : WriteNormalOK E s₀ (sp + (-16#64)) 16)
    (hNormS0 : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp + (-48#64) + BitVec.ofNat 64 j))
    (hNormS1 : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp + (-32#64) + BitVec.ofNat 64 j))
    (hNormS2 : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp + (-16#64) + BitVec.ofNat 64 j))
    (hLowS0 : (sp + (-48#64)).toNat + 16 ≤ 2 ^ 55)
    (hLowS1 : (sp + (-32#64)).toNat + 16 ≤ 2 ^ 55)
    (hLowS2 : (sp + (-16#64)).toNat + 16 ≤ 2 ^ 55)
    (hDisjS0_b0 : Disjoint64 (sp + (-48#64)) 16 bPtr 16)
    (hDisjS0_a0 : Disjoint64 (sp + (-48#64)) 16 aPtr 16)
    (hDisjS1_a0 : Disjoint64 (sp + (-32#64)) 16 aPtr 16)
    (hDisjS0_b1 : Disjoint64 (sp + (-48#64)) 16 (bPtr + 16#64) 16)
    (hDisjS1_b1 : Disjoint64 (sp + (-32#64)) 16 (bPtr + 16#64) 16)
    (hDisjS2_b1 : Disjoint64 (sp + (-16#64)) 16 (bPtr + 16#64) 16)
    (hDisjS0_a1 : Disjoint64 (sp + (-48#64)) 16 (aPtr + 16#64) 16)
    (hDisjS1_a1 : Disjoint64 (sp + (-32#64)) 16 (aPtr + 16#64) 16)
    (hDisjS2_a1 : Disjoint64 (sp + (-16#64)) 16 (aPtr + 16#64) 16)
    (hDisjR0_s0 : Disjoint64 rPtr 16 (sp + (-48#64)) 16)
    (hDisjR1_s0 : Disjoint64 (rPtr + 16#64) 16 (sp + (-48#64)) 16)
    (hReadBLo : ReadOK s₀ V bPtr 16 (pair16 b.d0 b.d1))
    (hReadBHi : ReadOK s₀ V (bPtr + 16#64) 16 (pair16 b.d2 b.d3))
    (hReadALo : ReadOK s₀ V aPtr 16 (pair16 a.d0 a.d1))
    (hReadAHi : ReadOK s₀ V (aPtr + 16#64) 16 (pair16 a.d2 a.d3))
    (hWrRLo : WriteNormalOK E s₀ rPtr 16) (hAlRLo : Mem.Store.isAligned rPtr 8 = true)
    (hWrRHi : WriteNormalOK E s₀ (rPtr + 16#64) 16) (hAlRHi : Mem.Store.isAligned (rPtr + 16#64) 8 = true) :
    ∃ g',
      (∀ (r : Nat) (hr : r < 31), 19 ≤ r → g'[r]'hr = g[r]'hr) ∧
      Contract E (pcAt base 0) retPC
        (atState s₀ g sp fl V)
        (atState s₀ g' sp none
          (patchLimbs4 (patchStack48 V sp (g[24]'(by decide)) (g[23]'(by decide)) (g[22]'(by decide)) (g[21]'(by decide)) (g[20]'(by decide)) (g[19]'(by decide))) rPtr (scMul a b))) := by
  obtain ⟨g', fl', hcal, hbody⟩ := ct_sc_mul_contract E good det s₀ base hCode g sp fl V rPtr aPtr bPtr a b
    hx0 hx1 hx2 hSpAl hWrS0 hWrS1 hWrS2 hNormS0 hNormS1 hNormS2 hLowS0 hLowS1 hLowS2
    hDisjS0_b0 hDisjS0_a0 hDisjS1_a0 hDisjS0_b1 hDisjS1_b1 hDisjS2_b1
    hDisjS0_a1 hDisjS1_a1 hDisjS2_a1 hDisjR0_s0 hDisjR1_s0
    hReadBLo hReadBHi hReadALo hReadAHi hWrRLo hAlRLo hWrRHi hAlRHi
  refine ⟨g', hcal, Contract.seq hbody ?_⟩
  exact stepRet good det ⟨30#5⟩ (hCode 268 (by decide)) hRetCode
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) hRetLow ((hcal 30 (by decide) (by decide)).trans hx30)

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul
end
