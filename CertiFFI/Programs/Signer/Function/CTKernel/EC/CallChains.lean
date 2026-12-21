/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.FeCallees

/-!
# Phase 2 EC Call-Chain Functional Soundness (`ct_ec.c` → `WeierstrassJac`)

Proves that the exact `ct_fe_*` call sequences and 4-limb loop bodies in `ct_ec.c`
implement the Layer-B algebraic specifications in `CertiFFI.Math.WeierstrassJac`:
1. `ctGejToAffine_chain`: `ct_gej_to_affine` → `a.toJacPt.toAff` (canonical `x, y`).
2. `ctGejDouble_chain`: `ct_gej_double` → `jacDouble a.toJacPt` (and `affDouble a.toJacPt.toAff`).
3. `ctGejAddGe_chain`: `ct_gej_add_ge` → `affAdd a.toJacPt.toAff b.toAffPt`.
4. `ctGejAdd_chain`: `ct_gej_add` → `affAdd a.toJacPt.toAff b.toJacPt.toAff`.
5. `ecmultGen_4limb_sound`: 4-limb × 16-nibble loop (`ct_ecmult_gen`) → `smul M k.val P`.
6. `ecmult_4limb_sound`: 4-limb × 64-bit loop (`ct_ecmult`) → `smul M k.val p`.

Standard 3 axioms only; consumes `WeierstrassJac` and `EC.FeCallees`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open CertiFFI.Math.Limbs4
open CertiFFI.Math.WeierstrassJac
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table

set_option autoImplicit false

/-! ## Field Compatibility Bridge (`feToFp` ↔ `FieldLaw Fp`) -/

/-- Compatibility of a `FieldLaw Fp` instance with standard arithmetic `mod secpP`. -/
structure FpCompat (FL : FieldLaw Fp) : Prop where
  zero_val : FL.zero.val = 0
  one_val : FL.one.val = 1
  add_val : ∀ a b : Fp, (FL.add a b).val = (a.val + b.val) % secpP
  mul_val : ∀ a b : Fp, (FL.mul a b).val = (a.val * b.val) % secpP

section FieldBridge
variable [FL : FieldLaw Fp] (hc : FpCompat FL)
include hc

theorem toFp_eq_zero_iff (a : Limbs4) :
    (feToFp a) = FL.zero ↔ a.val % secpP = 0 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simpa [feToFp, hc.zero_val] using hv
  · intro h
    apply Fin.ext
    simpa [feToFp, hc.zero_val] using h

theorem toFp_add_of_mod {a b out : Limbs4}
    (h : out.val % secpP = (a.val + b.val) % secpP) :
    (feToFp out) = FL.add (feToFp a) (feToFp b) := by
  apply Fin.ext
  change out.val % secpP = (FL.add (feToFp a) (feToFp b)).val
  rw [hc.add_val]
  change out.val % secpP = (a.val % secpP + b.val % secpP) % secpP
  rw [← Nat.add_mod, h]

theorem toFp_sub_of_mod {a b out : Limbs4}
    (h : (out.val + b.val) % secpP = a.val % secpP) :
    (feToFp out) = fsub (feToFp a) (feToFp b) := by
  have hadd : FL.add (feToFp out) (feToFp b) = (feToFp a) := by
    apply Fin.ext
    rw [hc.add_val, feToFp, feToFp, feToFp]
    simpa [Nat.add_mod] using h
  have hcancel : FL.add (FL.add (feToFp out) (feToFp b)) (FL.neg (feToFp b)) =
      FL.add (feToFp a) (FL.neg (feToFp b)) := by rw [hadd]
  rw [FL.add_assoc, FL.add_neg_cancel, add_zero_f] at hcancel
  exact hcancel

theorem toFp_mul_of_mod {a b out : Limbs4}
    (h : out.val % secpP = (a.val * b.val) % secpP) :
    (feToFp out) = FL.mul (feToFp a) (feToFp b) := by
  apply Fin.ext
  change out.val % secpP = (FL.mul (feToFp a) (feToFp b)).val
  rw [hc.mul_val]
  change out.val % secpP = (a.val % secpP * (b.val % secpP)) % secpP
  rw [← Nat.mul_mod, h]

theorem toFp_sqr_of_mod {a out : Limbs4}
    (h : out.val % secpP = (a.val * a.val) % secpP) :
    (feToFp out) = fsqr (feToFp a) :=
  toFp_mul_of_mod hc h

theorem toFp_inv_of_mod {a out : Limbs4}
    (hnz : (feToFp a) ≠ FL.zero)
    (h : a.val % secpP ≠ 0 → (a.val * out.val) % secpP = 1) :
    (feToFp out) = FL.inv (feToFp a) := by
  have hmod : a.val % secpP ≠ 0 := fun hz => hnz ((toFp_eq_zero_iff hc a).mpr hz)
  have hmul : FL.mul (feToFp a) (feToFp out) = FL.one := by
    apply Fin.ext
    rw [hc.mul_val, hc.one_val, feToFp, feToFp]
    have h1 := h hmod
    simpa [Nat.mul_mod] using h1
  exact (inv_eq_of_mul hmul).symm

theorem toFp_one_limbs :
    feToFp ({ d0 := 1#64, d1 := 0#64, d2 := 0#64, d3 := 0#64 } : Limbs4) = FL.one := by
  apply Fin.ext
  rw [feToFp, hc.one_val]
  decide

/-! ## 1. `ct_gej_to_affine` Call-Chain Soundness -/

/-- Exact call-chain soundness for `ct_gej_to_affine`:
the 8 FE calls (`is_zero`, `inv`, `sqr`, `mul`, `mul`, `mul`, `norm`, `norm`)
produce `r` with `r.toAffPt = a.toJacPt.toAff` and canonical `r.x, r.y`. -/
theorem ctGejToAffine_chain (a : GejVal)
    (zinv z2 z3 rx0 ry0 rx ry : Limbs4)
    (_hinv0 : a.z.val % secpP = 0 → zinv.val % secpP = 0)
    (hinv1 : a.z.val % secpP ≠ 0 → (a.z.val * zinv.val) % secpP = 1)
    (hz2 : z2.val % secpP = (zinv.val * zinv.val) % secpP)
    (hz3 : z3.val % secpP = (z2.val * zinv.val) % secpP)
    (hrx0 : rx0.val % secpP = (a.x.val * z2.val) % secpP)
    (hry0 : ry0.val % secpP = (a.y.val * z3.val) % secpP)
    (hrx_c : FeCanonical rx) (hrx_m : rx.val % secpP = rx0.val % secpP)
    (hry_c : FeCanonical ry) (hry_m : ry.val % secpP = ry0.val % secpP) :
    let inf : BitVec 64 := if a.z.val % secpP == 0 then 1#64 else 0#64
    let r : GeVal := { x := rx, y := ry, inf := inf }
    r.toAffPt = a.toJacPt.toAff ∧ FeCanonical r.x ∧ FeCanonical r.y := by
  refine ⟨?_, hrx_c, hry_c⟩
  dsimp only [GeVal.toAffPt, GejVal.toJacPt, JacPt.toAff]
  by_cases hz : a.z.val % secpP = 0
  · have hzf : (feToFp a.z) = FL.zero := (toFp_eq_zero_iff hc a.z).mpr hz
    have hbeq : (a.z.val % secpP == 0) = true := by simp [hz]
    simp [hbeq, hzf]
  · have hzf : (feToFp a.z) ≠ FL.zero := fun h => hz ((toFp_eq_zero_iff hc a.z).mp h)
    have hbeq : (a.z.val % secpP == 0) = false := by simp [hz]
    have hzi : (feToFp zinv) = FL.inv (feToFp a.z) := toFp_inv_of_mod hc hzf hinv1
    have hz2f : (feToFp z2) = fsqr (FL.inv (feToFp a.z)) := by
      rw [← hzi]; exact toFp_sqr_of_mod hc hz2
    have hz3f : (feToFp z3) = FL.mul (fsqr (FL.inv (feToFp a.z))) (FL.inv (feToFp a.z)) := by
      rw [← hz2f, ← hzi]; exact toFp_mul_of_mod hc hz3
    have hrxf : (feToFp rx) = FL.mul (feToFp a.x) (fsqr (FL.inv (feToFp a.z))) := by
      have h1 : (feToFp rx) = (feToFp rx0) := Fin.ext hrx_m
      rw [h1, ← hz2f]; exact toFp_mul_of_mod hc hrx0
    have hryf : (feToFp ry) = FL.mul (feToFp a.y) (FL.mul (fsqr (FL.inv (feToFp a.z))) (FL.inv (feToFp a.z))) := by
      have h1 : (feToFp ry) = (feToFp ry0) := Fin.ext hry_m
      rw [h1, ← hz3f]; exact toFp_mul_of_mod hc hry0
    simp [hbeq, hzf, hrxf, hryf]

/-! ## 2. `ct_gej_double` Call-Chain Soundness -/

/-- Exact 19-call chain soundness for `ct_gej_double`:
matches `ct_ec.c` lines 37-67 step by step and yields `r.toJacPt = jacDouble a.toJacPt`. -/
theorem ctGejDouble_chain (a : GejVal)
    (z3_0 z3 t1_0 t2_0 t2_1 t2_2 t3_0 x3_0 t3_1 x3_1 x3_2 x3_3 t2_3 y3_0
     t1_1 t1_2 t1_3 t1_4 y3_1 : Limbs4)
    (hz3_0 : z3_0.val % secpP = (a.y.val * a.z.val) % secpP)
    (hz3   : z3.val % secpP = (z3_0.val + z3_0.val) % secpP)
    (ht1_0 : t1_0.val % secpP = (a.y.val * a.y.val) % secpP)
    (ht2_0 : t2_0.val % secpP = (a.x.val * t1_0.val) % secpP)
    (ht2_1 : t2_1.val % secpP = (t2_0.val + t2_0.val) % secpP)
    (ht2_2 : t2_2.val % secpP = (t2_1.val + t2_1.val) % secpP)
    (ht3_0 : t3_0.val % secpP = (a.x.val * a.x.val) % secpP)
    (hx3_0 : x3_0.val % secpP = (t3_0.val + t3_0.val) % secpP)
    (ht3_1 : t3_1.val % secpP = (x3_0.val + t3_0.val) % secpP)
    (hx3_1 : x3_1.val % secpP = (t3_1.val * t3_1.val) % secpP)
    (hx3_2 : (x3_2.val + t2_2.val) % secpP = x3_1.val % secpP)
    (hx3_3 : (x3_3.val + t2_2.val) % secpP = x3_2.val % secpP)
    (ht2_3 : (t2_3.val + x3_3.val) % secpP = t2_2.val % secpP)
    (hy3_0 : y3_0.val % secpP = (t3_1.val * t2_3.val) % secpP)
    (ht1_1 : t1_1.val % secpP = (t1_0.val * t1_0.val) % secpP)
    (ht1_2 : t1_2.val % secpP = (t1_1.val + t1_1.val) % secpP)
    (ht1_3 : t1_3.val % secpP = (t1_2.val + t1_2.val) % secpP)
    (ht1_4 : t1_4.val % secpP = (t1_3.val + t1_3.val) % secpP)
    (hy3_1 : (y3_1.val + t1_4.val) % secpP = y3_0.val % secpP) :
    ({ x := x3_3, y := y3_1, z := z3 } : GejVal).toJacPt = jacDouble a.toJacPt := by
  have fz3_0 := toFp_mul_of_mod hc hz3_0
  have fz3   := toFp_add_of_mod hc hz3
  have ft1_0 := toFp_sqr_of_mod hc ht1_0
  have ft2_0 := toFp_mul_of_mod hc ht2_0
  have ft2_1 := toFp_add_of_mod hc ht2_1
  have ft2_2 := toFp_add_of_mod hc ht2_2
  have ft3_0 := toFp_sqr_of_mod hc ht3_0
  have fx3_0 := toFp_add_of_mod hc hx3_0
  have ft3_1 := toFp_add_of_mod hc ht3_1
  have fx3_1 := toFp_sqr_of_mod hc hx3_1
  have fx3_2 := toFp_sub_of_mod hc hx3_2
  have fx3_3 := toFp_sub_of_mod hc hx3_3
  have ft2_3 := toFp_sub_of_mod hc ht2_3
  have fy3_0 := toFp_mul_of_mod hc hy3_0
  have ft1_1 := toFp_sqr_of_mod hc ht1_1
  have ft1_2 := toFp_add_of_mod hc ht1_2
  have ft1_3 := toFp_add_of_mod hc ht1_3
  have ft1_4 := toFp_add_of_mod hc ht1_4
  have fy3_1 := toFp_sub_of_mod hc hy3_1
  dsimp only [GejVal.toJacPt, jacDouble, f2, f3, f4, f8]
  rw [fx3_3, fx3_2, fx3_1, fy3_1, fy3_0, ft2_3, fx3_3, fx3_2, fx3_1,
      ft3_1, fx3_0, ft3_0, ft2_2, ft2_1, ft2_0, ft1_4, ft1_3, ft1_2, ft1_1, ft1_0,
      fz3, fz3_0]

/-! ## 3. `ct_gej_add_ge` Call-Chain Soundness -/

/-- Exact call-chain soundness for `ct_gej_add_ge`:
matches `ct_ec.c` lines 70-117 and yields `r.toJacPt.toAff = affAdd a.toJacPt.toAff b.toAffPt`. -/
theorem ctGejAddGe_chain
    (a : GejVal) (b : GeVal)
    (z1z1 u2 s2_0 s2 h rr hh hhh v gx0 gx1 gx2 gx3 t1_0 gy0 t1_1 gy1 gz : Limbs4)
    (dbl : GejVal)
    (hz1z1 : z1z1.val % secpP = (a.z.val * a.z.val) % secpP)
    (hu2   : u2.val % secpP = (b.x.val * z1z1.val) % secpP)
    (hs2_0 : s2_0.val % secpP = (b.y.val * a.z.val) % secpP)
    (hs2   : s2.val % secpP = (s2_0.val * z1z1.val) % secpP)
    (hh_m  : (h.val + a.x.val) % secpP = u2.val % secpP)
    (hrr_m : (rr.val + a.y.val) % secpP = s2.val % secpP)
    (hhh2  : hh.val % secpP = (h.val * h.val) % secpP)
    (hhhh  : hhh.val % secpP = (h.val * hh.val) % secpP)
    (hv    : v.val % secpP = (a.x.val * hh.val) % secpP)
    (hgx0  : gx0.val % secpP = (rr.val * rr.val) % secpP)
    (hgx1  : (gx1.val + hhh.val) % secpP = gx0.val % secpP)
    (hgx2  : (gx2.val + v.val) % secpP = gx1.val % secpP)
    (hgx3  : (gx3.val + v.val) % secpP = gx2.val % secpP)
    (ht1_0 : (t1_0.val + gx3.val) % secpP = v.val % secpP)
    (hgy0  : gy0.val % secpP = (rr.val * t1_0.val) % secpP)
    (ht1_1 : t1_1.val % secpP = (a.y.val * hhh.val) % secpP)
    (hgy1  : (gy1.val + t1_1.val) % secpP = gy0.val % secpP)
    (hgz   : gz.val % secpP = (a.z.val * h.val) % secpP)
    (hdbl  : dbl.toJacPt = jacDouble a.toJacPt) :
    let a_inf  : BitVec 64 := if a.z.val % secpP == 0 then 1#64 else 0#64
    let b_inf  : BitVec 64 := b.inf &&& 1#64
    let h_zero : BitVec 64 := if h.val % secpP == 0 then 1#64 else 0#64
    let r_zero : BitVec 64 := if rr.val % secpP == 0 then 1#64 else 0#64
    let is_dbl : BitVec 64 := h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf)
    let gen0   : GejVal := { x := gx3, y := gy1, z := gz }
    let b_j    : GejVal := { x := b.x, y := b.y, z := { d0 := 1#64 - b_inf, d1 := 0#64, d2 := 0#64, d3 := 0#64 } }
    let r      : GejVal := gejCmovVal (gejCmovVal (gejCmovVal gen0 dbl is_dbl) b_j a_inf) a b_inf
    r.toJacPt.toAff = affAdd a.toJacPt.toAff b.toAffPt := by
  intro a_inf b_inf h_zero r_zero is_dbl gen0 b_j r
  rw [← jacAddGe_sound a.toJacPt b.toAffPt]
  have fz1z1 := toFp_sqr_of_mod hc hz1z1
  have fu2   := toFp_mul_of_mod hc hu2
  have fs2_0 := toFp_mul_of_mod hc hs2_0
  have fs2   := toFp_mul_of_mod hc hs2
  have fh    := toFp_sub_of_mod hc hh_m
  have frr   := toFp_sub_of_mod hc hrr_m
  have fhh   := toFp_sqr_of_mod hc hhh2
  have fhhh  := toFp_mul_of_mod hc hhhh
  have fv    := toFp_mul_of_mod hc hv
  have fgx0  := toFp_sqr_of_mod hc hgx0
  have fgx1  := toFp_sub_of_mod hc hgx1
  have fgx2  := toFp_sub_of_mod hc hgx2
  have fgx3  := toFp_sub_of_mod hc hgx3
  have ft1_0 := toFp_sub_of_mod hc ht1_0
  have fgy0  := toFp_mul_of_mod hc hgy0
  have ft1_1 := toFp_mul_of_mod hc ht1_1
  have fgy1  := toFp_sub_of_mod hc hgy1
  have fgz   := toFp_mul_of_mod hc hgz
  have hbinf_cases : b_inf = 0#64 ∨ b_inf = 1#64 := by
    have hlt2 : b_inf.toNat < 2 := by
      dsimp only [b_inf]
      rw [BitVec.toNat_and]
      have h1 : (1#64).toNat = 2 ^ 1 - 1 := rfl
      rw [h1, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by omega)
    match hbv : b_inf.toNat with
    | 0 => left; exact BitVec.eq_of_toNat_eq hbv
    | 1 => right; exact BitVec.eq_of_toNat_eq hbv
    | n + 2 => omega
  rcases hbinf_cases with hb0 | hb1
  · -- b is finite (b_inf = 0)
    have hb_aff : b.toAffPt = .pt (feToFp b.x) (feToFp b.y) := by
      unfold GeVal.toAffPt; change (if (b_inf == 1#64) then _ else _) = _; simp [hb0]
    rw [hb_aff]
    have hr_step1 : r = gejCmovVal (gejCmovVal gen0 dbl is_dbl) b_j a_inf := by
      simp [r, gejCmovVal, hb0]
    rw [hr_step1]
    by_cases haz : a.z.val % secpP = 0
    · -- a is infinity
      have hazf : a.toJacPt.z = FL.zero := (toFp_eq_zero_iff hc a.z).mpr haz
      have ha1 : a_inf = 1#64 := by simp [a_inf, haz]
      have hr_step2 : gejCmovVal (gejCmovVal gen0 dbl is_dbl) b_j a_inf = b_j := by
        simp [gejCmovVal, ha1]
      rw [hr_step2]
      have hbj_pt : b_j.toJacPt = ⟨(feToFp b.x), (feToFp b.y), FL.one⟩ := by
        dsimp only [GejVal.toJacPt, b_j]
        rw [hb0]
        exact congrArg (JacPt.mk (feToFp b.x) (feToFp b.y)) (toFp_one_limbs hc)
      rw [hbj_pt]
      simp [jacAddGe, hazf]
    · -- a is finite
      have hazf : a.toJacPt.z ≠ FL.zero := fun h => haz ((toFp_eq_zero_iff hc a.z).mp h)
      have ha0 : a_inf = 0#64 := by simp [a_inf, haz]
      have hr_step2 : gejCmovVal (gejCmovVal gen0 dbl is_dbl) b_j a_inf = gejCmovVal gen0 dbl is_dbl := by
        simp [gejCmovVal, ha0]
      rw [hr_step2]
      by_cases hhz : h.val % secpP = 0
      · have hhf : (feToFp h) = FL.zero := (toFp_eq_zero_iff hc h).mpr hhz
        have hhz1 : h_zero = 1#64 := by simp [h_zero, hhz]
        by_cases hrz : rr.val % secpP = 0
        · -- a == b (doubling case)
          have hrf : (feToFp rr) = FL.zero := (toFp_eq_zero_iff hc rr).mpr hrz
          have hrz1 : r_zero = 1#64 := by simp [r_zero, hrz]
          have his1 : is_dbl = 1#64 := by simp [is_dbl, hhz1, hrz1, ha0, hb0]
          have hr_step3 : gejCmovVal gen0 dbl is_dbl = dbl := by simp [gejCmovVal, his1]
          rw [hr_step3, hdbl]
          simp only [jacAddGe, hazf, ↓reduceIte]
          dsimp only [GejVal.toJacPt]
          simp only [← fz1z1, ← fu2, ← fs2_0, ← fs2, ← fh, ← frr, hhf, hrf, ↓reduceIte]
        · -- a == -b (inverse case: gen0.z = a.z * 0 = 0, so toAff = inf)
          have hrf : (feToFp rr) ≠ FL.zero := fun h0 => hrz ((toFp_eq_zero_iff hc rr).mp h0)
          have hrz0 : r_zero = 0#64 := by simp [r_zero, hrz]
          have his0 : is_dbl = 0#64 := by simp [is_dbl, hrz0]
          have hr_step3 : gejCmovVal gen0 dbl is_dbl = gen0 := by simp [gejCmovVal, his0]
          rw [hr_step3]
          simp only [jacAddGe, hazf, ↓reduceIte]
          dsimp only [GejVal.toJacPt]
          simp only [← fz1z1, ← fu2, ← fs2_0, ← fs2, ← fh, ← frr, hhf, hrf, ↓reduceIte]
          have hgenz : (feToFp gen0.z) = FL.zero := by
            dsimp only [gen0]
            rw [fgz, hhf, mul_zero_f]
          simp [JacPt.toAff, hgenz]
      · -- general case (h ≠ 0)
        have hhf : (feToFp h) ≠ FL.zero := fun h0 => hhz ((toFp_eq_zero_iff hc h).mp h0)
        have hhz0 : h_zero = 0#64 := by simp [h_zero, hhz]
        have his0 : is_dbl = 0#64 := by simp [is_dbl, hhz0]
        have hr_step3 : gejCmovVal gen0 dbl is_dbl = gen0 := by simp [gejCmovVal, his0]
        rw [hr_step3]
        simp only [jacAddGe, hazf]
        congr 1
        dsimp only [GejVal.toJacPt, gen0]
        simp only [← fz1z1, ← fu2, ← fs2_0, ← fs2, ← fh, ← frr, hhf, ↓reduceIte]
        rw [fgy1, fgy0, ft1_0, ft1_1, fgx3, fgx2, fgx1, fgx0, fgz, fv, fhhh, fhh]
  · -- b is infinity (b_inf = 1)
    have hb_aff : b.toAffPt = .inf := by
      unfold GeVal.toAffPt; change (if (b_inf == 1#64) then _ else _) = _; simp [hb1]
    rw [hb_aff]
    have hr_eq : r = a := by simp [r, gejCmovVal, hb1]
    rw [hr_eq]
    rfl

/-! ## 4. `ct_gej_add` Call-Chain Soundness -/

/-- Exact call-chain soundness for `ct_gej_add`:
matches `ct_ec.c` lines 120-167 and yields `r.toJacPt.toAff = affAdd a.toJacPt.toAff b.toJacPt.toAff`. -/
theorem ctGejAdd_chain
    (a b : GejVal)
    (z1z1 z2z2 u1 u2 s1_0 s1 s2_0 s2 h rr hh hhh v gx0 gx1 gx2 gx3 t1_0 gy0 t1_1 gy1 t1_2 gz : Limbs4)
    (dbl : GejVal)
    (hz1z1 : z1z1.val % secpP = (a.z.val * a.z.val) % secpP)
    (hz2z2 : z2z2.val % secpP = (b.z.val * b.z.val) % secpP)
    (hu1   : u1.val % secpP = (a.x.val * z2z2.val) % secpP)
    (hu2   : u2.val % secpP = (b.x.val * z1z1.val) % secpP)
    (hs1_0 : s1_0.val % secpP = (a.y.val * b.z.val) % secpP)
    (hs1   : s1.val % secpP = (s1_0.val * z2z2.val) % secpP)
    (hs2_0 : s2_0.val % secpP = (b.y.val * a.z.val) % secpP)
    (hs2   : s2.val % secpP = (s2_0.val * z1z1.val) % secpP)
    (hh_m  : (h.val + u1.val) % secpP = u2.val % secpP)
    (hrr_m : (rr.val + s1.val) % secpP = s2.val % secpP)
    (hhh2  : hh.val % secpP = (h.val * h.val) % secpP)
    (hhhh  : hhh.val % secpP = (h.val * hh.val) % secpP)
    (hv    : v.val % secpP = (u1.val * hh.val) % secpP)
    (hgx0  : gx0.val % secpP = (rr.val * rr.val) % secpP)
    (hgx1  : (gx1.val + hhh.val) % secpP = gx0.val % secpP)
    (hgx2  : (gx2.val + v.val) % secpP = gx1.val % secpP)
    (hgx3  : (gx3.val + v.val) % secpP = gx2.val % secpP)
    (ht1_0 : (t1_0.val + gx3.val) % secpP = v.val % secpP)
    (hgy0  : gy0.val % secpP = (rr.val * t1_0.val) % secpP)
    (ht1_1 : t1_1.val % secpP = (s1.val * hhh.val) % secpP)
    (hgy1  : (gy1.val + t1_1.val) % secpP = gy0.val % secpP)
    (ht1_2 : t1_2.val % secpP = (a.z.val * b.z.val) % secpP)
    (hgz   : gz.val % secpP = (t1_2.val * h.val) % secpP)
    (hdbl  : dbl.toJacPt = jacDouble a.toJacPt) :
    let a_inf  : BitVec 64 := if a.z.val % secpP == 0 then 1#64 else 0#64
    let b_inf  : BitVec 64 := if b.z.val % secpP == 0 then 1#64 else 0#64
    let h_zero : BitVec 64 := if h.val % secpP == 0 then 1#64 else 0#64
    let r_zero : BitVec 64 := if rr.val % secpP == 0 then 1#64 else 0#64
    let is_dbl : BitVec 64 := h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf)
    let gen0   : GejVal := { x := gx3, y := gy1, z := gz }
    let r      : GejVal := gejCmovVal (gejCmovVal (gejCmovVal gen0 dbl is_dbl) b a_inf) a b_inf
    r.toJacPt.toAff = affAdd a.toJacPt.toAff b.toJacPt.toAff := by
  intro a_inf b_inf h_zero r_zero is_dbl gen0 r
  rw [← jacAdd_sound a.toJacPt b.toJacPt]
  have fz1z1 := toFp_sqr_of_mod hc hz1z1
  have fz2z2 := toFp_sqr_of_mod hc hz2z2
  have fu1   := toFp_mul_of_mod hc hu1
  have fu2   := toFp_mul_of_mod hc hu2
  have fs1_0 := toFp_mul_of_mod hc hs1_0
  have fs1   := toFp_mul_of_mod hc hs1
  have fs2_0 := toFp_mul_of_mod hc hs2_0
  have fs2   := toFp_mul_of_mod hc hs2
  have fh    := toFp_sub_of_mod hc hh_m
  have frr   := toFp_sub_of_mod hc hrr_m
  have fhh   := toFp_sqr_of_mod hc hhh2
  have fhhh  := toFp_mul_of_mod hc hhhh
  have fv    := toFp_mul_of_mod hc hv
  have fgx0  := toFp_sqr_of_mod hc hgx0
  have fgx1  := toFp_sub_of_mod hc hgx1
  have fgx2  := toFp_sub_of_mod hc hgx2
  have fgx3  := toFp_sub_of_mod hc hgx3
  have ft1_0 := toFp_sub_of_mod hc ht1_0
  have fgy0  := toFp_mul_of_mod hc hgy0
  have ft1_1 := toFp_mul_of_mod hc ht1_1
  have fgy1  := toFp_sub_of_mod hc hgy1
  have ft1_2 := toFp_mul_of_mod hc ht1_2
  have fgz   := toFp_mul_of_mod hc hgz
  by_cases hbz : b.z.val % secpP = 0
  · have hbzf : b.toJacPt.z = FL.zero := (toFp_eq_zero_iff hc b.z).mpr hbz
    have hb1 : b_inf = 1#64 := by simp [b_inf, hbz]
    have hr_eq : r = a := by simp [r, gejCmovVal, hb1]
    rw [hr_eq]
    by_cases haz : a.z.val % secpP = 0
    · have hazf : a.toJacPt.z = FL.zero := (toFp_eq_zero_iff hc a.z).mpr haz
      simp [jacAdd, hazf, hbzf, JacPt.toAff]
    · have hazf : a.toJacPt.z ≠ FL.zero := fun h => haz ((toFp_eq_zero_iff hc a.z).mp h)
      simp [jacAdd, hazf, hbzf]
  · have hbzf : b.toJacPt.z ≠ FL.zero := fun h => hbz ((toFp_eq_zero_iff hc b.z).mp h)
    have hb0 : b_inf = 0#64 := by simp [b_inf, hbz]
    have hr1 : r = gejCmovVal (gejCmovVal gen0 dbl is_dbl) b a_inf := by
      simp [r, gejCmovVal, hb0]
    rw [hr1]
    by_cases haz : a.z.val % secpP = 0
    · have hazf : a.toJacPt.z = FL.zero := (toFp_eq_zero_iff hc a.z).mpr haz
      have ha1 : a_inf = 1#64 := by simp [a_inf, haz]
      have hr2 : gejCmovVal (gejCmovVal gen0 dbl is_dbl) b a_inf = b := by
        simp [gejCmovVal, ha1]
      rw [hr2]
      simp [jacAdd, hazf]
    · have hazf : a.toJacPt.z ≠ FL.zero := fun h => haz ((toFp_eq_zero_iff hc a.z).mp h)
      have ha0 : a_inf = 0#64 := by simp [a_inf, haz]
      have hr2 : gejCmovVal (gejCmovVal gen0 dbl is_dbl) b a_inf = gejCmovVal gen0 dbl is_dbl := by
        simp [gejCmovVal, ha0]
      rw [hr2]
      by_cases hhz : h.val % secpP = 0
      · have hhf : (feToFp h) = FL.zero := (toFp_eq_zero_iff hc h).mpr hhz
        have hhz1 : h_zero = 1#64 := by simp [h_zero, hhz]
        by_cases hrz : rr.val % secpP = 0
        · have hrf : (feToFp rr) = FL.zero := (toFp_eq_zero_iff hc rr).mpr hrz
          have hrz1 : r_zero = 1#64 := by simp [r_zero, hrz]
          have his1 : is_dbl = 1#64 := by simp [is_dbl, hhz1, hrz1, ha0, hb0]
          have hr3 : gejCmovVal gen0 dbl is_dbl = dbl := by simp [gejCmovVal, his1]
          rw [hr3, hdbl]
          simp only [jacAdd, hazf, hbzf, ↓reduceIte]
          dsimp only [GejVal.toJacPt]
          simp only [← fz1z1, ← fz2z2, ← fu1, ← fu2, ← fs1_0, ← fs1, ← fs2_0, ← fs2, ← fh, ← frr, hhf, hrf, ↓reduceIte]
        · have hrf : (feToFp rr) ≠ FL.zero := fun h0 => hrz ((toFp_eq_zero_iff hc rr).mp h0)
          have hrz0 : r_zero = 0#64 := by simp [r_zero, hrz]
          have his0 : is_dbl = 0#64 := by simp [is_dbl, hrz0]
          have hr3 : gejCmovVal gen0 dbl is_dbl = gen0 := by simp [gejCmovVal, his0]
          rw [hr3]
          simp only [jacAdd, hazf, hbzf, ↓reduceIte]
          dsimp only [GejVal.toJacPt]
          simp only [← fz1z1, ← fz2z2, ← fu1, ← fu2, ← fs1_0, ← fs1, ← fs2_0, ← fs2, ← fh, ← frr, hhf, hrf, ↓reduceIte]
          have hgenz : (feToFp gen0.z) = FL.zero := by
            dsimp only [gen0]
            rw [fgz, hhf, mul_zero_f]
          simp [JacPt.toAff, hgenz]
      · have hhf : (feToFp h) ≠ FL.zero := fun h0 => hhz ((toFp_eq_zero_iff hc h).mp h0)
        have hhz0 : h_zero = 0#64 := by simp [h_zero, hhz]
        have his0 : is_dbl = 0#64 := by simp [is_dbl, hhz0]
        have hr3 : gejCmovVal gen0 dbl is_dbl = gen0 := by simp [gejCmovVal, his0]
        rw [hr3]
        simp only [jacAdd, hazf, hbzf]
        congr 1
        dsimp only [GejVal.toJacPt, gen0]
        simp only [← fz1z1, ← fz2z2, ← fu1, ← fu2, ← fs1_0, ← fs1, ← fs2_0, ← fs2, ← fh, ← frr, hhf, ↓reduceIte]
        rw [fgy1, fgy0, ft1_0, ft1_1, fgx3, fgx2, fgx1, fgx0, fgz, ft1_2, fv, fhhh, fhh]

end FieldBridge

/-! ## 5 & 6. 4-Limb Scalar Multiplication Loop Bridges (`ct_ecmult_gen`, `ct_ecmult`) -/

section LimbLoops
variable {G : Type} (M : AddMonoidLaw G)

/-- Limb accessor `k.d[3 - l]` for `l ∈ {0, 1, 2, 3}` matching `ct_ec.c`'s `kp = &k->d[3]; kp--`. -/
def limbMSB (k : Limbs4) : Nat → BitVec 64
  | 0 => k.d3
  | 1 => k.d2
  | 2 => k.d1
  | _ => k.d0

theorem limbs4_val_lt_256 (k : Limbs4) : k.val < 2 ^ 256 := by
  unfold Limbs4.val
  have h0 := k.d0.isLt
  have h1 := k.d1.isLt
  have h2 := k.d2.isLt
  have h3 := k.d3.isLt
  omega

/-- Extract 4-bit nibble `j ∈ [0, 16)` (MSB→LSB) from a 64-bit limb: `(limb >> (60 - 4*j)) & 0xF`. -/
def limbNibble (limb : BitVec 64) (j : Nat) : Nat :=
  ((limb >>> (60 - 4 * j)) &&& 0xF#64).toNat

/-- Extract 1-bit `j ∈ [0, 64)` (MSB→LSB) from a 64-bit limb: `(limb >> (63 - j)) & 1`. -/
def limbBit (limb : BitVec 64) (j : Nat) : Nat :=
  ((limb >>> (63 - j)) &&& 1#64).toNat

/-- Inner 16-nibble loop of `ct_ecmult_gen` on a single 64-bit limb. -/
def ecmultGenInner (tbl : Nat → G) (limb : BitVec 64) (acc : G) : Nat → G
  | 0 => acc
  | n + 1 =>
    let prev := ecmultGenInner tbl limb acc n
    M.add (dbl4 M prev) (tbl (limbNibble limb n))

/-- Outer 4-limb loop of `ct_ecmult_gen` (`l = 0..3`, MSB limb first). -/
def ecmultGenOuter (tbl : Nat → G) (k : Limbs4) : Nat → G
  | 0 => M.zero
  | l + 1 => ecmultGenInner M tbl (limbMSB k l) (ecmultGenOuter tbl k l) 16

theorem limbNibble_eq (limb : BitVec 64) (j : Nat) :
    limbNibble limb j = (limb.toNat / 2 ^ (60 - 4 * j)) % 16 := by
  unfold limbNibble
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have h0f : (0xF#64).toNat = 2 ^ 4 - 1 := rfl
  rw [h0f, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem ecmultGenInner_sound (p : G) (tbl : Nat → G)
    (htbl : ∀ d < 16, tbl d = smul M d p)
    (limb : BitVec 64) (acc : G) (a : Nat) (hacc : acc = smul M a p) :
    ∀ n ≤ 16,
      ecmultGenInner M tbl limb acc n =
        smul M (a * 2 ^ (4 * n) + limb.toNat / 2 ^ (64 - 4 * n)) p := by
  intro n
  induction n with
  | zero =>
    intro _
    have hlt : limb.toNat < 2 ^ 64 := limb.isLt
    have hdiv : limb.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt
    simp [ecmultGenInner, hacc, hdiv]
  | succ m ih =>
    intro hm
    simp only [ecmultGenInner]
    rw [ih (by omega), dbl4_smul, limbNibble_eq limb m]
    have hlt16 : (limb.toNat / 2 ^ (60 - 4 * m)) % 16 < 16 := Nat.mod_lt _ (by omega)
    rw [htbl _ hlt16, ← smul_add]
    congr 1
    have hshift : 64 - 4 * m = (60 - 4 * m) + 4 := by omega
    have hpow : 2 ^ (64 - 4 * m) = 2 ^ (60 - 4 * m) * 16 := by
      rw [hshift, Nat.pow_add]
    have hdiv_step : 16 * (limb.toNat / 2 ^ (64 - 4 * m)) + (limb.toNat / 2 ^ (60 - 4 * m)) % 16 =
        limb.toNat / 2 ^ (60 - 4 * m) := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
      exact Nat.div_add_mod (limb.toNat / 2 ^ (60 - 4 * m)) 16
    have hpow4 : 2 ^ (4 * (m + 1)) = 2 ^ (4 * m) * 16 := by
      rw [show 4 * (m + 1) = 4 * m + 4 by omega, Nat.pow_add]
    have hsub : 64 - 4 * (m + 1) = 60 - 4 * m := by omega
    have hcomm : 16 * (a * 2 ^ (4 * m)) = a * (2 ^ (4 * m) * 16) := by
      rw [Nat.mul_comm 16, Nat.mul_assoc]
    rw [hpow4, hsub, ← hdiv_step, Nat.mul_add, hcomm]
    omega

/-- Exact 4-limb × 16-nibble soundness of `ct_ecmult_gen`: computes `k.val • P`. -/
theorem ecmultGen_4limb_sound (p : G) (tbl : Nat → G)
    (htbl : ∀ d < 16, tbl d = smul M d p) (k : Limbs4) :
    ecmultGenOuter M tbl k 4 = smul M k.val p := by
  have h0 : ecmultGenOuter M tbl k 0 = smul M 0 p := rfl
  have h1 : ecmultGenOuter M tbl k 1 = smul M k.d3.toNat p := by
    change ecmultGenInner M tbl k.d3 (ecmultGenOuter M tbl k 0) 16 = _
    rw [ecmultGenInner_sound M p tbl htbl k.d3 (ecmultGenOuter M tbl k 0) 0 h0 16 (Nat.le_refl 16)]
    simp
  have h2 : ecmultGenOuter M tbl k 2 = smul M (k.d3.toNat * 2 ^ 64 + k.d2.toNat) p := by
    change ecmultGenInner M tbl k.d2 (ecmultGenOuter M tbl k 1) 16 = _
    rw [ecmultGenInner_sound M p tbl htbl k.d2 (ecmultGenOuter M tbl k 1) k.d3.toNat h1 16 (Nat.le_refl 16)]
    simp
  have h3 : ecmultGenOuter M tbl k 3 =
      smul M ((k.d3.toNat * 2 ^ 64 + k.d2.toNat) * 2 ^ 64 + k.d1.toNat) p := by
    change ecmultGenInner M tbl k.d1 (ecmultGenOuter M tbl k 2) 16 = _
    rw [ecmultGenInner_sound M p tbl htbl k.d1 (ecmultGenOuter M tbl k 2) _ h2 16 (Nat.le_refl 16)]
    simp
  have h4 : ecmultGenOuter M tbl k 4 =
      smul M (((k.d3.toNat * 2 ^ 64 + k.d2.toNat) * 2 ^ 64 + k.d1.toNat) * 2 ^ 64 + k.d0.toNat) p := by
    change ecmultGenInner M tbl k.d0 (ecmultGenOuter M tbl k 3) 16 = _
    rw [ecmultGenInner_sound M p tbl htbl k.d0 (ecmultGenOuter M tbl k 3) _ h3 16 (Nat.le_refl 16)]
    simp
  rw [h4]
  congr 1
  unfold Limbs4.val
  omega

/-- Inner 64-bit loop of `ct_ecmult` on a single 64-bit limb. -/
def ecmultInner (p : G) (limb : BitVec 64) (acc : G) : Nat → G
  | 0 => acc
  | n + 1 =>
    let d := dbl M (ecmultInner p limb acc n)
    if limbBit limb n = 1 then M.add d p else d

/-- Outer 4-limb loop of `ct_ecmult` (`l = 0..3`, MSB limb first). -/
def ecmultOuter (p : G) (k : Limbs4) : Nat → G
  | 0 => M.zero
  | l + 1 => ecmultInner M p (limbMSB k l) (ecmultOuter p k l) 64

theorem limbBit_eq (limb : BitVec 64) (j : Nat) :
    limbBit limb j = (limb.toNat / 2 ^ (63 - j)) % 2 := by
  unfold limbBit
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have h1 : (1#64).toNat = 2 ^ 1 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem ecmultInner_sound (p : G) (limb : BitVec 64) (acc : G) (a : Nat)
    (hacc : acc = smul M a p) :
    ∀ n ≤ 64,
      ecmultInner M p limb acc n =
        smul M (a * 2 ^ n + limb.toNat / 2 ^ (64 - n)) p := by
  intro n
  induction n with
  | zero =>
    intro _
    have hlt : limb.toNat < 2 ^ 64 := limb.isLt
    have hdiv : limb.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt
    simp [ecmultInner, hacc, hdiv]
  | succ m ih =>
    intro hm
    simp only [ecmultInner]
    rw [ih (by omega)]
    have hdbl : dbl M (smul M (a * 2 ^ m + limb.toNat / 2 ^ (64 - m)) p) =
        smul M (2 * (a * 2 ^ m + limb.toNat / 2 ^ (64 - m))) p := by
      unfold dbl; rw [← smul_two_mul]
    rw [hdbl, limbBit_eq limb m]
    have hshift : 64 - m = (63 - m) + 1 := by omega
    have hpow : 2 ^ (64 - m) = 2 ^ (63 - m) * 2 := by
      rw [hshift, Nat.pow_add]
    have hdiv_step : 2 * (limb.toNat / 2 ^ (64 - m)) + (limb.toNat / 2 ^ (63 - m)) % 2 =
        limb.toNat / 2 ^ (63 - m) := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
      exact Nat.div_add_mod (limb.toNat / 2 ^ (63 - m)) 2
    have hsub : 64 - (m + 1) = 63 - m := by omega
    have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have hcomm : 2 * (a * 2 ^ m) = a * (2 ^ m * 2) := by
      rw [Nat.mul_comm 2, Nat.mul_assoc]
    by_cases hb : (limb.toNat / 2 ^ (63 - m)) % 2 = 1
    · simp only [hb, ↓reduceIte]
      have hstep : M.add (smul M (2 * (a * 2 ^ m + limb.toNat / 2 ^ (64 - m))) p) p =
          smul M (2 * (a * 2 ^ m + limb.toNat / 2 ^ (64 - m)) + 1) p := by
        rw [smul_add]; simp [smul, M.zero_add]
      rw [hstep]
      congr 1
      rw [hpow1, hsub, ← hdiv_step, hb, Nat.mul_add, Nat.add_assoc, hcomm]
    · simp only [hb, ↓reduceIte]
      have hb0 : (limb.toNat / 2 ^ (63 - m)) % 2 = 0 := by omega
      congr 1
      rw [hpow1, hsub, ← hdiv_step, hb0, Nat.add_zero, Nat.mul_add, hcomm]

/-- Exact 4-limb × 64-bit soundness of `ct_ecmult`: computes `k.val • p`. -/
theorem ecmult_4limb_sound (p : G) (k : Limbs4) :
    ecmultOuter M p k 4 = smul M k.val p := by
  have h0 : ecmultOuter M p k 0 = smul M 0 p := rfl
  have h1 : ecmultOuter M p k 1 = smul M k.d3.toNat p := by
    change ecmultInner M p k.d3 (ecmultOuter M p k 0) 64 = _
    rw [ecmultInner_sound M p k.d3 (ecmultOuter M p k 0) 0 h0 64 (Nat.le_refl 64)]
    simp
  have h2 : ecmultOuter M p k 2 = smul M (k.d3.toNat * 2 ^ 64 + k.d2.toNat) p := by
    change ecmultInner M p k.d2 (ecmultOuter M p k 1) 64 = _
    rw [ecmultInner_sound M p k.d2 (ecmultOuter M p k 1) k.d3.toNat h1 64 (Nat.le_refl 64)]
    simp
  have h3 : ecmultOuter M p k 3 =
      smul M ((k.d3.toNat * 2 ^ 64 + k.d2.toNat) * 2 ^ 64 + k.d1.toNat) p := by
    change ecmultInner M p k.d1 (ecmultOuter M p k 2) 64 = _
    rw [ecmultInner_sound M p k.d1 (ecmultOuter M p k 2) _ h2 64 (Nat.le_refl 64)]
    simp
  have h4 : ecmultOuter M p k 4 =
      smul M (((k.d3.toNat * 2 ^ 64 + k.d2.toNat) * 2 ^ 64 + k.d1.toNat) * 2 ^ 64 + k.d0.toNat) p := by
    change ecmultInner M p k.d0 (ecmultOuter M p k 3) 64 = _
    rw [ecmultInner_sound M p k.d0 (ecmultOuter M p k 3) _ h3 64 (Nat.le_refl 64)]
    simp
  rw [h4]
  congr 1
  unfold Limbs4.val
  omega

end LimbLoops

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
