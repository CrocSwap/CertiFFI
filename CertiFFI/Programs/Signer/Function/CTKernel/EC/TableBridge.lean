/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.FieldP

/-!
# `CT_G_TABLE` → `WeierstrassJac.affAdd` & `smul` Bridge

Connects the 16-entry secp256k1 generator table `Secp256k1Table.ctGTable` (with its
kernel-verified `ctGTable_onCurve` and `ctGTable_addSteps`) to `GeVal`, `GeCanonical`,
`WeierstrassJac.affAdd`, and `WeierstrassJac.smul`:
1. `ctGTableGeVal`: exact 16-entry `CT_G_TABLE` as `GeVal`s (`Limbs4.ofNat`).
2. `ctGTableGeVal_canonical`: every table entry `i < 16` satisfies `GeCanonical`.
3. `ctGTable_step_affAdd`: for every `i : Fin 15`,
   `(ctGTableGeVal (i.val + 1)).toAffPt = affAdd (ctGTableGeVal i.val).toAffPt (ctGTableGeVal 1).toAffPt`.
4. `ctGTable_eq_smul`: under any `AddMonoidLaw (AffPt Fp)` extending `affAdd`,
   `∀ d < 16, (ctGTableGeVal d).toAffPt = smul M d (ctGTableGeVal 1).toAffPt`.
5. `ecmultGen_secp256k1_sound`: end-to-end 4-limb × 16-nibble soundness of `ct_ecmult_gen`
   against `CT_G_TABLE`, producing `smul M k.val G`.

Standard 3 axioms only.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open CertiFFI.Math.Limbs4
open CertiFFI.Math.WeierstrassJac
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table

set_option autoImplicit false

/-! ## `CT_G_TABLE` as `GeVal`s -/

/-- Exact 16-entry `CT_G_TABLE` as `GeVal`s (out-of-bounds indices map to infinity). -/
def ctGTableGeVal (i : Nat) : GeVal :=
  if hi : i < 16 then
    let e := ctGTable ⟨i, hi⟩
    { x := Limbs4.ofNat e.x.toNat
      y := Limbs4.ofNat e.y.toNat
      inf := if e.inf then 1#64 else 0#64 }
  else
    { x := Limbs4.ofNat 0, y := Limbs4.ofNat 0, inf := 1#64 }

private theorem limbs4_ofNat_val_eq (n : Nat) (hn : n < 2 ^ 256) :
    (Limbs4.ofNat n).val = n := by
  unfold Limbs4.ofNat Limbs4.val
  simp only [BitVec.toNat_ofNat]
  omega

private theorem ctGTable_coords_lt_p :
    ∀ i : Fin 16, (ctGTable i).x.toNat < secpP ∧ (ctGTable i).y.toNat < secpP := by
  intro i; revert i; decide

private theorem secpP_lt_256 : secpP < 2 ^ 256 := by decide

/-- Every entry `i < 16` of `CT_G_TABLE` has canonical `< secpP` coordinates. -/
theorem ctGTableGeVal_canonical (i : Nat) (hi : i < 16) :
    GeCanonical (ctGTableGeVal i) := by
  unfold GeCanonical ctGTableGeVal
  simp only [hi, ↓reduceDIte]
  have ⟨hx, hy⟩ := ctGTable_coords_lt_p ⟨i, hi⟩
  have hlt := secpP_lt_256
  refine ⟨?_, ?_⟩
  · change (Limbs4.ofNat (ctGTable ⟨i, hi⟩).x.toNat).val < feP
    rw [limbs4_ofNat_val_eq _ (by omega), ← secpP_eq_feP]; exact hx
  · change (Limbs4.ofNat (ctGTable ⟨i, hi⟩).y.toNat).val < feP
    rw [limbs4_ofNat_val_eq _ (by omega), ← secpP_eq_feP]; exact hy

private theorem ctGTable_toAffPt_eq (i : Fin 16) :
    (ctGTableGeVal i.val).toAffPt =
      if (ctGTable i).inf then .inf
      else .pt ⟨(ctGTable i).x.toNat, (ctGTable_coords_lt_p i).1⟩
               ⟨(ctGTable i).y.toNat, (ctGTable_coords_lt_p i).2⟩ := by
  unfold ctGTableGeVal GeVal.toAffPt
  simp only [i.isLt, ↓reduceDIte]
  have ⟨hx, hy⟩ := ctGTable_coords_lt_p i
  have hlt := secpP_lt_256
  cases hinf : (ctGTable i).inf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : ((0#64 &&& 1#64) == 1#64) = false := rfl
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    congr 1 <;> apply Fin.ext
    · change (Limbs4.ofNat (ctGTable i).x.toNat).val % secpP = (ctGTable i).x.toNat
      rw [limbs4_ofNat_val_eq _ (by omega), Nat.mod_eq_of_lt hx]
    · change (Limbs4.ofNat (ctGTable i).y.toNat).val % secpP = (ctGTable i).y.toNat
      rw [limbs4_ofNat_val_eq _ (by omega), Nat.mod_eq_of_lt hy]
  · simp only [↓reduceIte]
    have h1 : ((1#64 &&& 1#64) == 1#64) = true := rfl
    simp only [h1, ↓reduceIte]

/-! ## `CT_G_TABLE[i+1] = affAdd CT_G_TABLE[i] G` -/

section TableAffAdd
variable [FL : FieldLaw Fp] (hc : FpCompat FL)
include hc

private theorem fp_sub_eq_iff (a b c : Fp) :
    c = fsub a b ↔ (c.val + b.val) % secpP = a.val := by
  constructor
  · intro h
    have h1 : FL.add c b = a := by
      rw [h]; unfold fsub
      rw [FL.add_assoc, neg_add_cancel_f, add_zero_f]
    have hv := congrArg Fin.val h1
    rw [hc.add_val] at hv
    exact hv
  · intro h
    have h1 : FL.add c b = a := by
      apply Fin.ext; rw [hc.add_val]; exact h
    have h2 : FL.add (FL.add c b) (FL.neg b) =
        FL.add a (FL.neg b) := by rw [h1]
    rw [FL.add_assoc, FL.add_neg_cancel, add_zero_f] at h2
    exact h2

private theorem fp_sub_eq_of_nat (a b : Fp) :
    (fsub a b).val = (a.val + secpP - b.val) % secpP := by
  have hlt : (a.val + secpP - b.val) % secpP < secpP := Nat.mod_lt _ secpP_pos
  have heq : (⟨(a.val + secpP - b.val) % secpP, hlt⟩ : Fp) = fsub a b := by
    rw [fp_sub_eq_iff hc]
    change ((a.val + secpP - b.val) % secpP + b.val) % secpP = a.val
    rw [Nat.mod_add_mod]
    have hb : b.val ≤ secpP := Nat.le_of_lt b.isLt
    have h1 : a.val + secpP - b.val + b.val = a.val + secpP := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  exact congrArg Fin.val heq.symm

/-- Every step `0 ≤ i < 15` of `CT_G_TABLE` satisfies `T[i + 1] = affAdd T[i] G`. -/
theorem ctGTable_step_affAdd (i : Fin 15) :
    (ctGTableGeVal (i.val + 1)).toAffPt =
      affAdd (ctGTableGeVal i.val).toAffPt (ctGTableGeVal 1).toAffPt := by
  have hstep := ctGTable_addSteps i
  rw [ctGTable_toAffPt_eq ⟨i.val + 1, by omega⟩,
      ctGTable_toAffPt_eq ⟨i.val, by omega⟩,
      ctGTable_toAffPt_eq ⟨1, by decide⟩]
  have hG_inf : (ctGTable ⟨1, by decide⟩).inf = false := by decide
  have hG_x : (ctGTable ⟨1, by decide⟩).x.toNat = secpGx := by decide
  have hG_y : (ctGTable ⟨1, by decide⟩).y.toNat = secpGy := by decide
  by_cases hi0 : i.val = 0
  · have h0_inf : (ctGTable ⟨i.val, by omega⟩).inf = true := by
      have : (⟨i.val, by omega⟩ : Fin 16) = ⟨0, by decide⟩ := Fin.ext hi0
      rw [this]; decide
    have h1_eq : (⟨i.val + 1, by omega⟩ : Fin 16) = ⟨1, by decide⟩ := Fin.ext (by simp [hi0])
    rw [h0_inf, h1_eq, hG_inf]
    simp [affAdd]
  · -- i ≥ 1
    unfold checkAddStep at hstep
    simp only [beq_iff_eq, hi0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hstep
    obtain ⟨⟨⟨⟨⟨hcur_inf, hnxt_inf⟩, hlam_lt⟩, hslope⟩, hxok⟩, hyok⟩ := hstep
    rw [hcur_inf, hnxt_inf, hG_inf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let xi : Fp := ⟨(ctGTable ⟨i.val, by omega⟩).x.toNat, (ctGTable_coords_lt_p ⟨i.val, by omega⟩).1⟩
    let yi : Fp := ⟨(ctGTable ⟨i.val, by omega⟩).y.toNat, (ctGTable_coords_lt_p ⟨i.val, by omega⟩).2⟩
    let xn : Fp := ⟨(ctGTable ⟨i.val + 1, by omega⟩).x.toNat, (ctGTable_coords_lt_p ⟨i.val + 1, by omega⟩).1⟩
    let yn : Fp := ⟨(ctGTable ⟨i.val + 1, by omega⟩).y.toNat, (ctGTable_coords_lt_p ⟨i.val + 1, by omega⟩).2⟩
    let gx : Fp := ⟨(ctGTable ⟨1, by decide⟩).x.toNat, (ctGTable_coords_lt_p ⟨1, by decide⟩).1⟩
    let gy : Fp := ⟨(ctGTable ⟨1, by decide⟩).y.toNat, (ctGTable_coords_lt_p ⟨1, by decide⟩).2⟩
    let lam : Fp := ⟨stepSlope i.val, hlam_lt⟩
    change AffPt.pt xn yn = affAdd (.pt xi yi) (.pt gx gy)
    have hx_rel : xn = fsub (fsub (fsqr lam) xi) gx := by
      have h1 : (xn.val + (xi.val + gx.val) % secpP) % secpP = (lam.val * lam.val) % secpP := by
        rw [Nat.add_mod_mod, ← Nat.add_assoc]
        dsimp only [xn, xi, gx, lam]
        rw [hG_x]
        exact hxok
      have h2 : FL.add xn (FL.add xi gx) = fsqr lam := by
        apply Fin.ext; unfold fsqr; rw [hc.add_val, hc.add_val, hc.mul_val]; exact h1
      have h3 : FL.add (FL.add xn xi) gx = fsqr lam := by
        rw [FL.add_assoc]; exact h2
      have h4 : FL.add xn xi = fsub (fsqr lam) gx := by
        have := congrArg (fun u => FL.add u (FL.neg gx)) h3
        rw [FL.add_assoc, FL.add_neg_cancel, add_zero_f] at this
        exact this
      have h5 : xn = fsub (fsub (fsqr lam) gx) xi := by
        have := congrArg (fun u => FL.add u (FL.neg xi)) h4
        rw [FL.add_assoc, FL.add_neg_cancel, add_zero_f] at this
        exact this
      rw [h5]; unfold fsub
      rw [FL.add_assoc, FL.add_comm (FL.neg gx), ← FL.add_assoc]
    have hy_rel : yn = fsub (FL.mul lam (fsub xi xn)) yi := by
      rw [fp_sub_eq_iff hc]
      rw [hc.mul_val, fp_sub_eq_of_nat hc, Nat.mul_mod_mod]
      simpa [yn, yi, xi, xn, lam] using hyok
    by_cases hi1 : i.val = 1
    · -- i = 1: doubling G + G = 2G
      simp only [hi1, ↓reduceIte, beq_iff_eq] at hslope
      have hxi_eq : xi = gx := by
        apply Fin.ext; dsimp only [xi, gx]
        have : (⟨i.val, by omega⟩ : Fin 16) = ⟨1, by decide⟩ := Fin.ext hi1
        rw [this]
      have hyi_eq : yi = gy := by
        apply Fin.ext; dsimp only [yi, gy]
        have : (⟨i.val, by omega⟩ : Fin 16) = ⟨1, by decide⟩ := Fin.ext hi1
        rw [this]
      have hyi_nz : yi ≠ FL.zero := by
        intro hz
        have hv := congrArg Fin.val hz
        rw [hc.zero_val] at hv
        dsimp only [yi] at hv
        have : (⟨i.val, by omega⟩ : Fin 16) = ⟨1, by decide⟩ := Fin.ext hi1
        rw [this] at hv
        exact absurd hv (by decide)
      have h2y_nz : f2 yi ≠ FL.zero := f2_ne_zero hyi_nz
      have hmul_slope : FL.mul (f2 yi) lam = f3 (fsqr xi) := by
        apply Fin.ext
        unfold f3 f2 fsqr
        rw [hc.mul_val, hc.add_val, hc.add_val, hc.add_val, hc.mul_val]
        rw [Nat.mod_mul_mod]
        have h3m : (((xi.val * xi.val) % secpP + (xi.val * xi.val) % secpP) % secpP +
            (xi.val * xi.val) % secpP) % secpP = (3 * xi.val * xi.val) % secpP := by
          rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.mod_add_mod,
              Nat.add_comm ((xi.val * xi.val) % secpP), ← Nat.add_assoc, Nat.add_mod_mod]
          have hlin : xi.val * xi.val + xi.val * xi.val + xi.val * xi.val = 3 * (xi.val * xi.val) := by omega
          rw [hlin, ← Nat.mul_assoc]
        rw [h3m]
        have hL : yi.val + yi.val = 2 * yi.val := by omega
        rw [hL]
        dsimp only [xi, yi, lam]
        simp only [hi1] at hslope ⊢
        exact hslope
      have hlam_eq : lam = FL.mul (f3 (fsqr xi)) (FL.inv (f2 yi)) := by
        have := congrArg (fun u => FL.mul u (FL.inv (f2 yi))) hmul_slope
        rw [FL.mul_comm (f2 yi) lam, FL.mul_assoc,
            FL.mul_inv_cancel (f2 yi) h2y_nz, mul_one_f] at this
        exact this
      rw [hxi_eq, hyi_eq]
      simp only [affAdd, ↓reduceIte, affDouble]
      rw [← hxi_eq, ← hyi_eq]
      simp only [hyi_nz, ↓reduceIte]
      rw [← hlam_eq, hy_rel, hx_rel, hxi_eq]
    · -- 2 ≤ i < 15: distinct x-coordinates
      simp only [hi1, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hslope
      obtain ⟨hxne_nat, hslope_mod⟩ := hslope
      have hxne : xi ≠ gx := by
        intro heq; apply hxne_nat
        have hv := congrArg Fin.val heq
        dsimp only [xi, gx] at hv
        rw [hG_x] at hv
        exact hv
      have hdx_nz : fsub gx xi ≠ FL.zero := by
        intro hz
        have := (fsub_eq_zero_iff gx xi).mp hz
        exact hxne this.symm
      have hmul_slope : FL.mul (fsub xi gx) lam = fsub yi gy := by
        apply Fin.ext
        rw [hc.mul_val, fp_sub_eq_of_nat hc, fp_sub_eq_of_nat hc, Nat.mod_mul_mod]
        dsimp only [xi, yi, gx, gy, lam]
        rw [hG_x, hG_y]
        exact hslope_mod
      have hmul_neg : FL.mul (fsub gx xi) lam = fsub gy yi := by
        have hneg_x : fsub gx xi = FL.neg (fsub xi gx) := by
          unfold fsub; rw [neg_add_f, neg_neg_f, FL.add_comm]
        have hneg_y : fsub gy yi = FL.neg (fsub yi gy) := by
          unfold fsub; rw [neg_add_f, neg_neg_f, FL.add_comm]
        rw [hneg_x, hneg_y, neg_mul_f, hmul_slope]
      have hlam_eq : lam = FL.mul (fsub gy yi) (FL.inv (fsub gx xi)) := by
        have := congrArg (fun u => FL.mul u (FL.inv (fsub gx xi))) hmul_neg
        rw [FL.mul_comm (fsub gx xi) lam, FL.mul_assoc,
            FL.mul_inv_cancel (fsub gx xi) hdx_nz, mul_one_f] at this
        exact this
      simp only [affAdd, hxne, ↓reduceIte]
      rw [← hlam_eq, hy_rel, hx_rel]

/-- Under any `AddMonoidLaw (AffPt Fp)` extending `affAdd` with identity `.inf`,
every entry `d < 16` of `CT_G_TABLE` equals `d • G`. -/
theorem ctGTable_eq_smul (M : AddMonoidLaw (AffPt Fp))
    (hzero : M.zero = .inf) (hadd : ∀ a b, M.add a b = affAdd a b) :
    ∀ d < 16, (ctGTableGeVal d).toAffPt = smul M d (ctGTableGeVal 1).toAffPt := by
  intro d
  induction d with
  | zero =>
    intro _
    change (ctGTableGeVal (⟨0, by decide⟩ : Fin 16).val).toAffPt = smul M 0 (ctGTableGeVal 1).toAffPt
    rw [ctGTable_toAffPt_eq ⟨0, by decide⟩]
    have h0 : (ctGTable ⟨0, by decide⟩).inf = true := by decide
    rw [h0]
    simp [smul, hzero]
  | succ k ih =>
    intro hk
    rw [ctGTable_step_affAdd hc ⟨k, by omega⟩, ih (by omega), ← hadd, ← smul_succ]

/-- End-to-end secp256k1 4-limb × 16-nibble soundness for `ct_ecmult_gen` using `CT_G_TABLE`. -/
theorem ecmultGen_secp256k1_sound (M : AddMonoidLaw (AffPt Fp))
    (hzero : M.zero = .inf) (hadd : ∀ a b, M.add a b = affAdd a b) (k : Limbs4) :
    ecmultGenOuter M (fun i => (ctGTableGeVal i).toAffPt) k 4 =
      smul M k.val (ctGTableGeVal 1).toAffPt :=
  ecmultGen_4limb_sound M (ctGTableGeVal 1).toAffPt (fun i => (ctGTableGeVal i).toAffPt)
    (ctGTable_eq_smul hc M hzero hadd) k

end TableAffAdd

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
