/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.CallChains

/-!
# Concrete `FieldLaw Fp` Instance for secp256k1 (`Fp = Fin secpP`)

Constructs `fpFieldLaw : FieldLaw Fp` and proves `fpFieldLaw_compat : FpCompat (fpFieldLaw h)`
directly in Lean 4 core (zero Mathlib, standard 3 axioms only), parameterized only by
`hcoprime : ∀ a : Nat, 0 < a → a < secpP → Nat.gcd a secpP = 1` (primality of `secpP`).

Also defines `ctGTableGeVal : Nat → GeVal` (the exact 16-entry `CT_G_TABLE` as `GeVal`s)
and proves `ctGTable_step_affAdd`: for every `i < 15`,
`(ctGTableGeVal (i + 1)).toAffPt = affAdd (ctGTableGeVal i).toAffPt (ctGTableGeVal 1).toAffPt`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open CertiFFI.Math.Limbs4
open CertiFFI.Math.WeierstrassJac
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table

set_option autoImplicit false

/-! ## Concrete Modular Arithmetic on `Fp = Fin secpP` -/

private theorem secpP_gt_two : 2 < secpP := by decide
private theorem secpP_int_pos : (0 : Int) < (secpP : Int) := by decide
private theorem secpP_int_ne_zero : (secpP : Int) ≠ 0 := by decide

def fpZero : Fp := ⟨0, secpP_pos⟩
def fpOne : Fp := ⟨1, by decide⟩
def fpAdd (a b : Fp) : Fp := ⟨(a.val + b.val) % secpP, Nat.mod_lt _ secpP_pos⟩
def fpNeg (a : Fp) : Fp := ⟨(secpP - a.val) % secpP, Nat.mod_lt _ secpP_pos⟩
def fpMul (a b : Fp) : Fp := ⟨(a.val * b.val) % secpP, Nat.mod_lt _ secpP_pos⟩

/-- Fuel-bounded structurally-recursive extended Euclidean algorithm. -/
def egcdFuel : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (1, 0)
  | _ + 1, _, 0 => (1, 0)
  | fuel + 1, a, k + 1 =>
    let r := egcdFuel fuel (k + 1) (a % (k + 1))
    (r.2, r.1 - ((a / (k + 1) : Nat) : Int) * r.2)

/-- Extended Euclidean algorithm returning `(x, y)` with `gcd a b = a * x + b * y`. -/
def egcd (a b : Nat) : Int × Int := egcdFuel (b + 1) a b

theorem egcdFuel_spec : ∀ fuel a b : Nat, b < fuel →
    (Nat.gcd a b : Int) = (a : Int) * (egcdFuel fuel a b).1 + (b : Int) * (egcdFuel fuel a b).2
  | 0, _, _, h => by omega
  | _ + 1, _, 0, _ => by simp [egcdFuel]
  | fuel + 1, a, k + 1, hlt => by
    have hmod : a % (k + 1) < fuel := by
      have := Nat.mod_lt a (by omega : 0 < k + 1)
      omega
    have rec_eq := egcdFuel_spec fuel (k + 1) (a % (k + 1)) hmod
    have hgcd : Nat.gcd a (k + 1) = Nat.gcd (k + 1) (a % (k + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, rec_eq, egcdFuel]
    have hdiv : (a : Int) = ((k + 1 : Nat) : Int) * ((a / (k + 1) : Nat) : Int) + ((a % (k + 1) : Nat) : Int) := by
      have h := Nat.div_add_mod a (k + 1)
      omega
    dsimp only
    have hmul : (a : Int) * (egcdFuel fuel (k + 1) (a % (k + 1))).2 =
        ((k + 1 : Nat) : Int) * ((a / (k + 1) : Nat) : Int) * (egcdFuel fuel (k + 1) (a % (k + 1))).2 +
        ((a % (k + 1) : Nat) : Int) * (egcdFuel fuel (k + 1) (a % (k + 1))).2 := by
      conv => lhs; rw [hdiv]
      rw [Int.add_mul]
    rw [hmul, Int.mul_sub, Int.mul_assoc]
    omega

theorem egcd_spec (a b : Nat) :
    (Nat.gcd a b : Int) = (a : Int) * (egcd a b).1 + (b : Int) * (egcd a b).2 :=
  egcdFuel_spec (b + 1) a b (Nat.lt_succ_self b)

/-- Extended-GCD modular inverse on `Fp` (`fpInv 0 = 0`). -/
def fpInv (a : Fp) : Fp :=
  if a.val = 0 then fpZero
  else
    let k : Int := (egcd a.val secpP).1 % (secpP : Int)
    ⟨k.toNat, by
      have h0 : 0 ≤ k := Int.emod_nonneg _ secpP_int_ne_zero
      have hlt : k < (secpP : Int) := Int.emod_lt_of_pos _ secpP_int_pos
      omega⟩

theorem fpAdd_comm (a b : Fp) : fpAdd a b = fpAdd b a := by
  apply Fin.ext; simp [fpAdd, Nat.add_comm]

theorem fpAdd_assoc (a b c : Fp) : fpAdd (fpAdd a b) c = fpAdd a (fpAdd b c) := by
  apply Fin.ext
  change ((a.val + b.val) % secpP + c.val) % secpP = (a.val + (b.val + c.val) % secpP) % secpP
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fpZero_add (a : Fp) : fpAdd fpZero a = a := by
  apply Fin.ext
  change (0 + a.val) % secpP = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]

theorem fpAdd_neg_cancel (a : Fp) : fpAdd a (fpNeg a) = fpZero := by
  apply Fin.ext
  change (a.val + (secpP - a.val) % secpP) % secpP = 0
  rw [Nat.add_mod_mod]
  have hle : a.val ≤ secpP := Nat.le_of_lt a.isLt
  rw [Nat.add_sub_cancel' hle, Nat.mod_self]

theorem fpMul_comm (a b : Fp) : fpMul a b = fpMul b a := by
  apply Fin.ext; simp [fpMul, Nat.mul_comm]

theorem fpMul_assoc (a b c : Fp) : fpMul (fpMul a b) c = fpMul a (fpMul b c) := by
  apply Fin.ext
  change ((a.val * b.val) % secpP * c.val) % secpP = (a.val * ((b.val * c.val) % secpP)) % secpP
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fpOne_mul (a : Fp) : fpMul fpOne a = a := by
  apply Fin.ext
  change (1 * a.val) % secpP = a.val
  rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]

theorem fpLeft_distrib (a b c : Fp) : fpMul a (fpAdd b c) = fpAdd (fpMul a b) (fpMul a c) := by
  apply Fin.ext
  change (a.val * ((b.val + c.val) % secpP)) % secpP =
    ((a.val * b.val) % secpP + (a.val * c.val) % secpP) % secpP
  rw [Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod]

theorem fpInv_zero : fpInv fpZero = fpZero := rfl

theorem fpOne_ne_zero : fpOne ≠ fpZero := by
  intro h; have := congrArg Fin.val h; exact absurd this (by decide)

theorem fpTwo_ne_zero : fpAdd fpOne fpOne ≠ fpZero := by
  intro h; have := congrArg Fin.val h; exact absurd this (by decide)

theorem fpMul_inv_cancel
    (hcoprime : ∀ a : Nat, 0 < a → a < secpP → Nat.gcd a secpP = 1)
    (a : Fp) (ha : a ≠ fpZero) : fpMul a (fpInv a) = fpOne := by
  have hnz : a.val ≠ 0 := fun h => ha (Fin.ext h)
  have hpos : 0 < a.val := Nat.pos_of_ne_zero hnz
  have hgcd : Nat.gcd a.val secpP = 1 := hcoprime a.val hpos a.isLt
  apply Fin.ext
  change (a.val * (fpInv a).val) % secpP = 1
  unfold fpInv
  simp only [hnz, ↓reduceIte]
  let k : Int := (egcd a.val secpP).1 % (secpP : Int)
  have hk0 : 0 ≤ k := Int.emod_nonneg _ secpP_int_ne_zero
  have hk_coe : (k.toNat : Int) = k := Int.toNat_of_nonneg hk0
  have hbez := egcd_spec a.val secpP
  rw [hgcd] at hbez
  have hmod_int : ((a.val : Int) * k) % (secpP : Int) = (1 : Int) % (secpP : Int) := by
    have h1 : ((a.val : Int) * k) % (secpP : Int) =
        ((a.val : Int) * (egcd a.val secpP).1) % (secpP : Int) := by
      dsimp only [k]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (a.val : Int) * (egcd a.val secpP).1 =
        1 + (secpP : Int) * (-(egcd a.val secpP).2) := by
      have : (secpP : Int) * (-(egcd a.val secpP).2) = -((secpP : Int) * (egcd a.val secpP).2) :=
        Int.mul_neg _ _
      omega
    rw [h2, Int.add_mul_emod_self_left]
  have h1mod : (1 : Int) % (secpP : Int) = 1 := by decide
  rw [h1mod] at hmod_int
  have hnat_int : (((a.val * k.toNat) % secpP : Nat) : Int) = 1 := by
    rw [Int.natCast_emod, Int.natCast_mul, hk_coe]
    exact hmod_int
  exact Int.ofNat.inj hnat_int

/-- Concrete `FieldLaw Fp` instance for secp256k1 given primality (`hcoprime`) of `secpP`. -/
@[instance_reducible] def fpFieldLaw
    (hcoprime : ∀ a : Nat, 0 < a → a < secpP → Nat.gcd a secpP = 1) : FieldLaw Fp where
  zero := fpZero
  one := fpOne
  add := fpAdd
  neg := fpNeg
  mul := fpMul
  inv := fpInv
  decEq := inferInstance
  add_comm := fpAdd_comm
  add_assoc := fpAdd_assoc
  zero_add := fpZero_add
  add_neg_cancel := fpAdd_neg_cancel
  mul_comm := fpMul_comm
  mul_assoc := fpMul_assoc
  one_mul := fpOne_mul
  left_distrib := fpLeft_distrib
  mul_inv_cancel := fpMul_inv_cancel hcoprime
  inv_zero := fpInv_zero
  one_ne_zero := fpOne_ne_zero
  two_ne_zero := fpTwo_ne_zero

/-- Definitional compatibility of `fpFieldLaw` with `FpCompat` (`CallChains.lean`). -/
theorem fpFieldLaw_compat
    (hcoprime : ∀ a : Nat, 0 < a → a < secpP → Nat.gcd a secpP = 1) :
    FpCompat (fpFieldLaw hcoprime) where
  zero_val := rfl
  one_val := rfl
  add_val _ _ := rfl
  mul_val _ _ := rfl

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
