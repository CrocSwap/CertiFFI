/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.FlagValue
public import CertiFFI.Card.Entry.CallSafety.StoreMap
public import CertiFFI.Card.Walk.ByteResult

/-! Low bits of a register computation. Each rule derives the low `k` bits of
a result from those of its operands, so a value goal can speak about elements
of the declared width. A step that needs higher bits must first be evaluated
at its own width. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.StoreLoop.Low
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl
set_option autoImplicit false

variable {w k b : Nat} {x y : BitVec w} {p q : BitVec k}

theorem add (h : k ≤ w) (hx : x.setWidth k = p) (hy : y.setWidth k = q) :
    (x + y).setWidth k = p + q := by rw [BitVec.setWidth_add _ _ h, hx, hy]

theorem mul (h : k ≤ w) (hx : x.setWidth k = p) (hy : y.setWidth k = q) :
    (x * y).setWidth k = p * q := by rw [BitVec.setWidth_mul _ _ h, hx, hy]

theorem sub (h : k ≤ w) (hx : x.setWidth k = p) (hy : y.setWidth k = q) :
    (x - y).setWidth k = p - q := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h, hx, BitVec.sub_eq_add_neg, ← hy,
    BitVec.neg_eq_not_add, BitVec.setWidth_add _ _ h, BitVec.setWidth_not h, BitVec.neg_eq_not_add]
  congr 2
  exact BitVec.setWidth_ofNat_of_le h 1

theorem and (hx : x.setWidth k = p) (hy : y.setWidth k = q) :
    (x &&& y).setWidth k = p &&& q := by rw [BitVec.setWidth_and, hx, hy]

theorem or (hx : x.setWidth k = p) (hy : y.setWidth k = q) :
    (x ||| y).setWidth k = p ||| q := by rw [BitVec.setWidth_or, hx, hy]

theorem xor (hx : x.setWidth k = p) (hy : y.setWidth k = q) :
    (x ^^^ y).setWidth k = p ^^^ q := by rw [BitVec.setWidth_xor, hx, hy]

theorem not (h : k ≤ w) (hx : x.setWidth k = p) : (~~~x).setWidth k = ~~~p := by
  rw [BitVec.setWidth_not h, hx]

/-- MVN reads the zero register on the left. -/
theorem mvn (h : k ≤ w) (hx : x.setWidth k = p) : (0#w ||| ~~~x).setWidth k = ~~~p := by
  rw [BitVec.zero_or]
  exact not h hx

/-- NEG subtracts from the zero register. -/
theorem neg (h : k ≤ w) (hx : x.setWidth k = p) : (0#w - x).setWidth k = -p := by
  rw [sub (p := 0#k) h (BitVec.setWidth_ofNat_of_le h 0) hx, BitVec.zero_sub]

theorem shl (n : Nat) (h : k ≤ w) (hx : x.setWidth k = p) : (x <<< n).setWidth k = p <<< n := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.setWidth_mul _ _ h, hx]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_twoPow, hi, decide_true, Bool.true_and]
  by_cases e : n = i
  · simp only [e, hi, (show i < w by omega)]
  · simp only [e, decide_false, Bool.and_false]

/-- A mask that keeps all observed bits. -/
theorem masked {m : BitVec w} (ones : m.setWidth k = BitVec.allOnes k) (hx : x.setWidth k = p) :
    (x &&& m).setWidth k = p := by
  rw [BitVec.setWidth_and, hx, ones, BitVec.and_allOnes]

/-- A mask that clears the unspecified bits above a declared narrow value. -/
theorem unmask {m : BitVec w} {v : BitVec b} (mask : m = (BitVec.allOnes b).setWidth w)
    (h : k ≤ w) (hx : x.setWidth b = v) : (x &&& m).setWidth k = v.setWidth k := by
  subst mask
  subst v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi,
    decide_true, Bool.true_and, (show i < w by omega)]
  exact Bool.and_comm _ _

/-- Pass a value through a wider or equally wide register. -/
theorem via {t : BitVec b} (h : k ≤ w) (hx : t.setWidth k = p) :
    (t.setWidth w).setWidth k = p := by rw [BitVec.setWidth_setWidth_of_le _ h, hx]

theorem own (v : BitVec k) : v.setWidth k = v := BitVec.setWidth_eq v

theorem cut {v : BitVec b} (h : k ≤ b) (hx : x.setWidth b = v) : x.setWidth k = v.setWidth k := by
  rw [← hx, BitVec.setWidth_setWidth_of_le _ h]

/-- Evaluate an operation at its own width, then observe some of its bits. -/
theorem at_width {r v : BitVec w} (eq : r = v) : r.setWidth k = v.setWidth k := by rw [eq]

theorem arg {v : BitVec w} (h : x.setWidth w = v) : x = v := (BitVec.setWidth_eq x).symm.trans h

/-- Shift right a zero-extended value and observe only its own width. -/
theorem shr {v : BitVec k} (n : Nat) (h : k ≤ w) (hx : x = v.setWidth w) :
    (x >>> n).setWidth k = v >>> n := by
  subst x
  apply BitVec.eq_of_toNat_eq
  have wide : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h
  have fit := v.isLt
  have less : v.toNat >>> n < 2 ^ k := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) fit
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le fit wide), BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt less]

/-- Models usually rotate left. AArch64 only rotates right. -/
theorem rotateLeft32 (v : BitVec 32) (n : Nat) :
    v.rotateLeft n = v.rotateRight (32 - n % 32) := by
  unfold BitVec.rotateLeft BitVec.rotateRight BitVec.rotateLeftAux BitVec.rotateRightAux
  by_cases h : n % 32 = 0
  · simp [h]
    rw [BitVec.ushiftRight_eq_zero (by decide), BitVec.or_zero]
  rw [Nat.mod_eq_of_lt (show 32 - n % 32 < 32 by omega),
    show 32 - (32 - n % 32) = n % 32 by omega, BitVec.or_comm]

/-- The bits that a store of each size takes from its data register. -/
theorem data (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31)
    (size : b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64) :
    LdstKit.storeData b r (KitL1.onGpr g) = g[r.toNat].setWidth b := by
  have cut (n : Nat) (hn : n ≤ 64) : g[r.toNat].extractLsb' 0 n = g[r.toNat].setWidth n :=
    (BitVec.setWidth_eq_extractLsb' hn).symm
  rcases size with e | e | e | e <;> subst b <;>
    simp only [LdstKit.storeData, Nat.ne_of_lt hr, ↓reduceIte, KitL1.onGpr,
      Vector.getElem?_eq_getElem hr, Option.getD_some, Nat.reduceEqDiff]
  · exact cut 8 (by decide)
  · exact cut 16 (by decide)
  · exact cut 32 (by decide)
  · exact (BitVec.setWidth_eq _).symm

theorem data_zero (g : Vector (BitVec 64) 31) (size : b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64) :
    LdstKit.storeData b 31 (KitL1.onGpr g) = 0#b := by
  rcases size with e | e | e | e <;> subst b <;> rfl

/-- A 32-bit multiply-add is specified on integers. -/
theorem madd32 (a b c : BitVec 32) :
    ArmFull.Functions.integer_subrange ((c.toNat : Int) + (a.toNat : Int) * (b.toNat : Int)) 31 0 =
      c + a * b := by
  rw [← Int.natCast_mul, ← Int.natCast_add]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 32 (BitVec.ofInt 33 _)).toNat = _
  rw [BitVec.ofInt_natCast, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
    Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 33 from ⟨2, by decide⟩)]
  have sum : (c + a * b).toNat = (c.toNat + a.toNat * b.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod_mod]
  exact sum.symm

theorem mul32 (a b : BitVec 32) :
    ArmFull.Functions.integer_subrange (((0#32).toNat : Int) + (a.toNat : Int) * (b.toNat : Int)) 31 0 =
      a * b := by rw [madd32, BitVec.zero_add]

theorem mov (hx : x.setWidth k = p) : (0#w ||| x).setWidth k = p := by rw [BitVec.zero_or, hx]

theorem read {r v : BitVec 64} (eq : r = v) {p : BitVec k} (h : v.setWidth k = p) :
    r.setWidth k = p := by rw [eq, h]

open CertiFFI.Card.Walk (Bytes patch)

theorem store (V : Bytes) (a : BitVec 64) (g : Vector (BitVec 64) 31) (r : BitVec 5) (n : Nat)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (hr : r.toNat < 31) {d : BitVec (n * 8)}
    (h : g[r.toNat].setWidth (n * 8) = d) :
    patch V a n (fun j => (Sail.BitVec.castWidth (m := n * 8)
      (LdstKit.storeData (n * 8) r (KitL1.onGpr g))).extractLsb' (8 * j) 8) =
    patch V a n (fun j => d.extractLsb' (8 * j) 8) := by
  rw [data g r hr (by omega), h]
  rcases size with e | e | e | e <;> subst n <;> rfl

theorem store_zero (V : Bytes) (a : BitVec 64) (g : Vector (BitVec 64) 31) (n : Nat)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    patch V a n (fun j => (Sail.BitVec.castWidth (m := n * 8)
      (LdstKit.storeData (n * 8) 31 (KitL1.onGpr g))).extractLsb' (8 * j) 8) =
    patch V a n (fun j => (0#(n * 8)).extractLsb' (8 * j) 8) := by
  rw [data_zero g (by omega)]
  rcases size with e | e | e | e <;> subst n <;> rfl

end CertiFFI.Card.Entry.CallSafety.StoreLoop.Low
end

/-! Countdown tests for descending byte stores. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.FlagValue
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

/-- CSET NE supplies one only while the tested countdown is positive. -/
theorem nonzeroUnit (wide : Bool) (x : BitVec 64) (positive : 0 < x.toNat) :
    choose wide true false 0#4 (arithmetic true x 0#64) 0#64 0#64 = 1#64 := by
  have ne : x ≠ 0#64 := by
    intro h
    rw [h] at positive
    exact Nat.lt_irrefl 0 positive
  rw [setBit, eq64, beq_false_of_ne ne]
  rfl

/-- B.HI after comparing the old count with one tests for another visit. -/
theorem moreThanOne {i n : Nat} (x : BitVec 64) (count : x.toNat = n - i) :
    condHolds 8#4 (arithmetic true x 1#64) = decide (i + 1 < n) := by
  rw [hi64]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, BitVec.lt_def, count]
  change 1 < n - i ↔ _
  omega

end CertiFFI.Card.Entry.CallSafety.FlagValue
end
