/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
/-!
# `Release.Export.D2049.RatCarrier`: WITNESS-ONLY real carrier

WITNESS-ONLY real carrier (reviewer-2 2026-12-17 10:27Z, option (1)). A D2049 joint witness whose
claim needs SOME `real` with `[SailReal real] [SailReal.Laws real]` (e.g. to obtain a `ReachExec`
through a `UserCycle`) exhibits this one: core `Rat` with `sqrt?` always `none`, and `Laws`
proved from core `Rat` lemmas (the model's `lawsRat` proof, which Release/Export may not import).
No claim, card statement or non-witness lemma is stated at it; only `Release/Export/D2049/*`
witness modules import it. The instances are `def`s, not global instances: use `letI`.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
open Sail Sail.SailReal

/-- WITNESS-ONLY real carrier: core `Rat` operations, `sqrt?` always `none`. -/
@[instance_reducible] def ratReal : SailReal Rat where
  ofInt n := (n : Rat)
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  floor := Rat.floor
  le a b := decide (a ≤ b)
  lt a b := decide (a < b)
  beq a b := decide (a = b)
  sqrt? _ := none
  powNat := ⟨fun x n => x ^ n, by
    intro x n
    induction n with
    | zero => simp [realNpowSpec]
    | succ n ih =>
      simpa only [realNpowSpec, Rat.pow_succ] using congrArg (fun y : Rat => y * x) ih⟩

/-- WITNESS-ONLY real carrier: `ratReal` is lawful (core `Rat` lemmas; std3). -/
theorem ratLaws : @Laws Rat ratReal := by
  letI := ratReal
  have rat_le (a b : Rat) : le a b = decide (a ≤ b) := rfl
  have rat_lt (a b : Rat) : lt a b = decide (a < b) := rfl
  have rat_add (a b : Rat) : add a b = a + b := rfl
  have rat_mul (a b : Rat) : mul a b = a * b := rfl
  have rat_zero : (zero : Rat) = 0 := rfl
  have rat_ofInt (n : Int) : (ofInt n : Rat) = (n : Rat) := rfl
  have rat_floor (a : Rat) : floor a = a.floor := rfl
  exact {
    add_assoc := Rat.add_assoc
    add_comm := Rat.add_comm
    add_zero := fun a => by show a + 0 = a; exact Rat.add_zero a
    add_neg := fun a => by show a + -a = 0; simp [Rat.add_neg_cancel]
    mul_assoc := Rat.mul_assoc
    mul_comm := Rat.mul_comm
    mul_one := fun a => by show a * 1 = a; simp
    mul_add := Rat.mul_add
    zero_ne_one := by show (0 : Rat) ≠ 1; simp
    mul_inv := fun a h => by
      show a * a⁻¹ = 1
      exact Rat.mul_inv_cancel a (by rw [← rat_zero]; exact h)
    inv_zero := by show (0 : Rat)⁻¹ = 0; simp
    ofInt_add := fun m n => Rat.intCast_add m n
    ofInt_mul := fun m n => Rat.intCast_mul m n
    le_refl := fun a => by simp [rat_le]
    le_trans := fun a b c h1 h2 => by
      simp only [rat_le, decide_eq_true_eq] at *; exact Rat.le_trans h1 h2
    le_antisymm := fun a b h1 h2 => by
      simp only [rat_le, decide_eq_true_eq] at *; exact Rat.le_antisymm h1 h2
    le_total := fun a b => by simp only [rat_le, decide_eq_true_eq]; exact Rat.le_total
    add_le_add_left := fun a b c h => by
      simp only [rat_le, rat_add, decide_eq_true_eq] at *; exact Rat.add_le_add_left.mpr h
    mul_nonneg := fun a b ha hb => by
      simp only [rat_le, rat_mul, rat_zero, decide_eq_true_eq] at *; exact Rat.mul_nonneg ha hb
    lt_iff := fun a b => by
      simp only [rat_le, rat_lt]
      by_cases h : a < b
      · have h1 : ¬ b ≤ a := Rat.not_le.mpr h
        have h2 : a ≤ b := Rat.le_of_lt h
        simp [h, h1, h2]
      · have h1 : b ≤ a := Rat.not_lt.mp h
        simp [h, h1]
    beq_iff := fun a b => by show decide (a = b) = true ↔ a = b; simp
    floor_le := fun x => by
      simp only [rat_le, rat_ofInt, rat_floor, decide_eq_true_eq]; exact Rat.floor_le x
    lt_floor_add_one := fun x => by
      simp only [rat_lt, rat_ofInt, rat_floor, decide_eq_true_eq]; exact Rat.lt_floor_add_one x
    sqrt?_sound := fun x y h => by cases h }

end CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
