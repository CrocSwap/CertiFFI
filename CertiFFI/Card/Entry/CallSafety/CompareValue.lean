/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.FlagValue
public import CertiFFI.Card.Entry.CallSafety.LoopControl
public import CertiFFI.Card.Walk.OpStepCompare

/-! Conditions on NZCV as conditions on the compared values.

`arithmetic true a b` holds the flags of CMP and SUBS, `arithmetic false a b` those of CMN and
ADDS, and `logical r` those of TST and ANDS. For each of them every condition code is a relation
between bit vectors (unsigned) or between their signed values. The statements are uniform in the
register width, which is 32 or 64 bits. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.CompareValue
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open FlagValue
set_option autoImplicit false

/-- The two register widths. -/
abbrev Width (w : Nat) : Prop := w = 32 ∨ w = 64

def packed (n z c v : Bool) : BitVec 4 :=
  BitVec.ofBool n +++ BitVec.ofBool z +++ BitVec.ofBool c +++ BitVec.ofBool v

/-- The condition codes over the four flags. -/
theorem holds (n z c v : Bool) :
    condHolds 0#4 (packed n z c v) = z ∧ condHolds 1#4 (packed n z c v) = !z ∧
    condHolds 2#4 (packed n z c v) = c ∧ condHolds 3#4 (packed n z c v) = !c ∧
    condHolds 4#4 (packed n z c v) = n ∧ condHolds 5#4 (packed n z c v) = !n ∧
    condHolds 6#4 (packed n z c v) = v ∧ condHolds 7#4 (packed n z c v) = !v ∧
    condHolds 8#4 (packed n z c v) = (c && !z) ∧ condHolds 9#4 (packed n z c v) = !(c && !z) ∧
    condHolds 10#4 (packed n z c v) = (n == v) ∧ condHolds 11#4 (packed n z c v) = !(n == v) ∧
    condHolds 12#4 (packed n z c v) = (!z && n == v) ∧
    condHolds 13#4 (packed n z c v) = !(!z && n == v) := by
  revert n z c v
  decide +kernel

theorem always (fl : BitVec 4) : condHolds 14#4 fl = decide True ∧ condHolds 15#4 fl = decide True := by
  revert fl
  decide +kernel

theorem flip (cond : BitVec 4) (h : cond.toNat < 14) (fl : BitVec 4) :
    condHolds cond fl = !condHolds (cond ^^^ 1#4) fl := by
  revert h fl cond
  decide +kernel

private theorem sign32 (r : BitVec 32) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access r 31]) = BitVec.ofBool r.msb := by
  simp only [Sail.BitVec.join1, Sail.BitVec.access, BitVec.msb, BitVec.getMsbD]
  rw [getElem!_pos r 31 (by decide)]
  simp
  cases r[31] <;> rfl

private theorem zero {w : Nat} (r : BitVec w) :
    (if ArmFull.Functions.IsZero r then 1#1 else 0#1) = BitVec.ofBool (r == 0) := by
  have z : ArmFull.Functions.IsZero r = (r == 0) := by
    unfold ArmFull.Functions.IsZero
    apply congrArg (fun b => r == b)
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.castWidth, Sail.BitVec.length]
  rw [z]
  cases (r == 0) <;> rfl

private theorem bit (p : Prop) [Decidable p] :
    (if p then 0#1 else 1#1) = BitVec.ofBool (decide ¬p) := by
  by_cases h : p <;> simp [h]

/-- Flags of a sum with carry. N and Z describe the result, C and V compare it with the
unbounded sum. -/
theorem sum_flags {w : Nat} (hw : Width w) (x y : BitVec w) (c : BitVec 1) :
    (ArmFull.Functions.AddWithCarry x y c).2 =
      packed (x + y + c.setWidth w).msb (x + y + c.setWidth w == 0)
        (decide (2^w ≤ x.toNat + y.toNat + c.toNat))
        (decide ((x + y + c.setWidth w).toInt ≠ x.toInt + y.toInt + c.toNat)) := by
  have carry : (decide ¬((x + y + c.setWidth w).toNat : Int) = (x.toNat : Int) + y.toNat + c.toNat) =
      decide (2^w ≤ x.toNat + y.toNat + c.toNat) := by
    have hc : c.toNat < 2 := c.isLt
    have hx := x.isLt
    have hy := y.isLt
    rcases hw with rfl | rfl <;>
    · simp only [BitVec.toNat_add, BitVec.toNat_setWidth, decide_eq_decide]
      omega
  rw [← carry, packed]
  rcases hw with rfl | rfl
  · rw [KitL1.awc32_flags, zero, bit, bit, ← sign32]
  · rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, zero, bit, bit,
      ← IsaWitness.ModelIface.KitL1BitsM.nbit64]

private theorem notInt {w : Nat} (hw : Width w) (b : BitVec w) : (~~~b).toInt = -b.toInt - 1 := by
  rw [BitVec.toInt_not, BitVec.toInt_eq_toNat_bmod]
  have := b.isLt
  rcases hw with rfl | rfl <;>
  · simp only [Int.bmod]
    split <;> split <;> omega

/-- N differs from V exactly when the unbounded signed result is negative. -/
private theorem signs {w : Nat} (pos : 0 < w) (r : BitVec w) (d : Int)
    (h : r.toInt = d.bmod (2^w)) (lo : -2^w ≤ d) (hi : d < 2^w) :
    (r.msb == decide (r.toInt ≠ d)) = decide (0 ≤ d) := by
  rw [BitVec.msb_eq_toInt, h]
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  have two : (2 : Int)^(k+1) = 2 * 2^k := by rw [Int.pow_succ, Int.mul_comm]
  have cast : ((2^(k+1) : Nat) : Int) = 2 * 2^k := by rw [Int.natCast_pow]; exact two
  have hp : (0 : Int) < 2^k := Int.pow_pos (by decide)
  rw [two] at lo hi
  generalize (2 : Int)^k = p at *
  have near (e : Int) (l : -p ≤ e) (u : e < p) : e.bmod (2^(k+1)) = e :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  by_cases big : p ≤ d
  · have e := near (d - 2 * p) (by omega) (by omega)
    rw [← cast, Int.sub_bmod_right] at e
    omega
  by_cases small : d < -p
  · have e := near (d + 2 * p) (by omega) (by omega)
    rw [← cast, Int.add_bmod_right] at e
    omega
  · have e := near d (by omega) (by omega)
    omega

private theorem positive {w : Nat} (hw : Width w) : 0 < w := by
  rcases hw with rfl | rfl <;> decide

private theorem bounds {w : Nat} (hw : Width w) (a : BitVec w) :
    ∃ p : Int, (2 : Int)^w = 2 * p ∧ -p ≤ a.toInt ∧ a.toInt < p := by
  refine ⟨2^(w-1), ?_, a.le_toInt, BitVec.toInt_lt⟩
  rcases hw with rfl | rfl <;> decide

/-! ## Comparison: CMP and SUBS -/

theorem sub_flags {w : Nat} (hw : Width w) (a b : BitVec w) :
    arithmetic true a b = packed (a - b).msb (a - b == 0) (decide (b ≤ a))
      (decide ((a - b).toInt ≠ a.toInt - b.toInt)) := by
  change (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 = _
  have diff : a + ~~~b + (1#1).setWidth w = a - b := by
    have := b.isLt
    rcases hw with rfl | rfl <;> bv_omega
  rw [sum_flags hw, diff, notInt hw, BitVec.toNat_not]
  have := b.isLt
  congr 1
  · rw [decide_eq_decide, BitVec.le_def]
    change _ ≤ _ + _ + 1 ↔ _
    omega
  · rw [show a.toInt + (-b.toInt - 1) + ((1#1).toNat : Int) = a.toInt - b.toInt by
      change _ + _ + 1 = _; omega]

section
variable {w : Nat} (hw : Width w) (a b : BitVec w)
include hw

theorem sub_eq : condHolds 0#4 (arithmetic true a b) = decide (a = b) := by
  rw [sub_flags hw, (holds ..).1, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  rw [BitVec.sub_eq_iff_eq_add, show (0 : BitVec w) + b = b from BitVec.zero_add b]

theorem sub_ne : condHolds 1#4 (arithmetic true a b) = decide (a ≠ b) := by
  rw [flip _ (by decide)]
  change (!condHolds 0#4 _) = _
  rw [sub_eq hw, decide_not]

theorem sub_hs : condHolds 2#4 (arithmetic true a b) = decide (b ≤ a) := by
  rw [sub_flags hw, (holds ..).2.2.1]

theorem sub_lo : condHolds 3#4 (arithmetic true a b) = decide (a < b) := by
  rw [sub_flags hw, (holds ..).2.2.2.1, ← decide_not, decide_eq_decide]
  exact BitVec.not_le

theorem sub_mi : condHolds 4#4 (arithmetic true a b) = decide ((a - b).toInt < 0) := by
  rw [sub_flags hw, (holds ..).2.2.2.2.1, BitVec.msb_eq_toInt]

theorem sub_pl : condHolds 5#4 (arithmetic true a b) = decide (0 ≤ (a - b).toInt) := by
  rw [flip _ (by decide)]
  change (!condHolds 4#4 _) = _
  rw [sub_mi hw, ← decide_not, decide_eq_decide]
  exact Int.not_lt

theorem sub_vs : condHolds 6#4 (arithmetic true a b) = decide (BitVec.ssubOverflow a b = true) := by
  rw [sub_flags hw, (holds ..).2.2.2.2.2.2.1, decide_eq_decide]
  constructor
  · exact fun h => Classical.byContradiction fun n => h (BitVec.toInt_sub_of_not_ssubOverflow n)
  · intro h e
    have lo := (a - b).le_toInt
    have hi := BitVec.toInt_lt (x := a - b)
    simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq] at h
    omega

theorem sub_vc : condHolds 7#4 (arithmetic true a b) = decide (¬BitVec.ssubOverflow a b = true) := by
  rw [flip _ (by decide)]
  change (!condHolds 6#4 _) = _
  rw [sub_vs hw, decide_not]

theorem sub_hi : condHolds 8#4 (arithmetic true a b) = decide (b < a) := by
  have e := sub_eq hw a b
  rw [sub_flags hw, (holds ..).1] at e
  rw [sub_flags hw, (holds ..).2.2.2.2.2.2.2.2.1, e, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    BitVec.lt_def, BitVec.le_def, ← BitVec.toNat_inj]
  omega

theorem sub_ls : condHolds 9#4 (arithmetic true a b) = decide (a ≤ b) := by
  rw [flip _ (by decide)]
  change (!condHolds 8#4 _) = _
  rw [sub_hi hw, ← decide_not, decide_eq_decide]
  exact BitVec.not_lt

theorem sub_ge : condHolds 10#4 (arithmetic true a b) = decide (b.toInt ≤ a.toInt) := by
  obtain ⟨p, two, la, ha⟩ := bounds hw a
  obtain ⟨q, two', lb, hb⟩ := bounds hw b
  rw [sub_flags hw, (holds ..).2.2.2.2.2.2.2.2.2.2.1,
    signs (positive hw) _ _ BitVec.toInt_sub (by omega) (by omega), decide_eq_decide]
  omega

theorem sub_lt : condHolds 11#4 (arithmetic true a b) = decide (a.toInt < b.toInt) := by
  rw [flip _ (by decide)]
  change (!condHolds 10#4 _) = _
  rw [sub_ge hw, ← decide_not, decide_eq_decide]
  exact Int.not_le

theorem sub_gt : condHolds 12#4 (arithmetic true a b) = decide (b.toInt < a.toInt) := by
  have e := sub_eq hw a b
  have g := sub_ge hw a b
  rw [sub_flags hw, (holds ..).1] at e
  rw [sub_flags hw, (holds ..).2.2.2.2.2.2.2.2.2.2.1] at g
  rw [sub_flags hw, (holds ..).2.2.2.2.2.2.2.2.2.2.2.2.1, e, g, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    ← BitVec.toInt_inj]
  omega

theorem sub_le : condHolds 13#4 (arithmetic true a b) = decide (a.toInt ≤ b.toInt) := by
  rw [flip _ (by decide)]
  change (!condHolds 12#4 _) = _
  rw [sub_gt hw, ← decide_not, decide_eq_decide]
  exact Int.not_lt

end

/-! ## Addition: CMN and ADDS

`negate` turns CMN with a nonzero constant into the comparison with its negation. -/

theorem negate {w : Nat} (hw : Width w) (a b c : BitVec w)
    (h : b + c = 0 ∧ b ≠ 0 ∧ b.toNat < 2^(w-1)) : arithmetic false a b = arithmetic true a c := by
  have hb : c = 0 - b := by
    have := h.1
    rcases hw with rfl | rfl <;> bv_omega
  subst hb
  have inv : ~~~(0 - b) = b - 1#w := by
    rcases hw with rfl | rfl <;> bv_omega
  have nz : b.toNat ≠ 0 := fun e => h.2.1 (BitVec.eq_of_toNat_eq (by simpa using e))
  change (ArmFull.Functions.AddWithCarry a b 0#1).2 =
    (ArmFull.Functions.AddWithCarry a (~~~(0 - b)) 1#1).2
  have val : (b - 1#w).toNat = b.toNat - 1 := by
    have := b.isLt
    rcases hw with rfl | rfl <;> bv_omega
  have int : (b - 1#w).toInt = b.toInt - 1 := by
    have := h.2.2
    have two : 2 * 2^(w-1) = 2^w := by rcases hw with rfl | rfl <;> decide
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, val]
    split <;> split <;> omega
  have sum : a + (b - 1#w) + (1#1).setWidth w = a + b + (0#1).setWidth w := by
    rcases hw with rfl | rfl <;> bv_omega
  rw [inv, sum_flags hw, sum_flags hw, sum, val, int]
  have nat : a.toNat + (b.toNat - 1) + (1#1).toNat = a.toNat + b.toNat + (0#1).toNat := by
    change _ + _ + 1 = _ + _ + 0
    omega
  have ints : a.toInt + (b.toInt - 1) + ((1#1).toNat : Int) = a.toInt + b.toInt + ((0#1).toNat : Int) := by
    change _ + _ + 1 = _ + _ + 0
    omega
  rw [nat, ints]

theorem add_flags {w : Nat} (hw : Width w) (a b : BitVec w) :
    arithmetic false a b = packed (a + b).msb (a + b == 0) (decide (a + b < a))
      (decide ((a + b).toInt ≠ a.toInt + b.toInt)) := by
  change (ArmFull.Functions.AddWithCarry a b 0#1).2 = _
  have sum : a + b + (0#1).setWidth w = a + b := by simp
  rw [sum_flags hw, sum]
  congr 1
  · rw [decide_eq_decide, BitVec.lt_def]
    change _ ≤ _ + _ + 0 ↔ _
    have := a.isLt
    have := b.isLt
    rw [BitVec.toNat_add]
    rcases hw with rfl | rfl <;> omega
  · rw [show a.toInt + b.toInt + ((0#1).toNat : Int) = a.toInt + b.toInt by
      change _ + _ + 0 = _; omega]

section
variable {w : Nat} (hw : Width w) (a b : BitVec w)
include hw

theorem add_eq : condHolds 0#4 (arithmetic false a b) = decide (a + b = 0) := by
  rw [add_flags hw, (holds ..).1, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

theorem add_ne : condHolds 1#4 (arithmetic false a b) = decide (a + b ≠ 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 0#4 _) = _
  rw [add_eq hw, decide_not]

/-- The carry of an addition: the sum wrapped around. -/
theorem add_hs : condHolds 2#4 (arithmetic false a b) = decide (a + b < a) := by
  rw [add_flags hw, (holds ..).2.2.1]

theorem add_lo : condHolds 3#4 (arithmetic false a b) = decide (a ≤ a + b) := by
  rw [add_flags hw, (holds ..).2.2.2.1, ← decide_not, decide_eq_decide]
  exact BitVec.not_lt

theorem add_mi : condHolds 4#4 (arithmetic false a b) = decide ((a + b).toInt < 0) := by
  rw [add_flags hw, (holds ..).2.2.2.2.1, BitVec.msb_eq_toInt]

theorem add_pl : condHolds 5#4 (arithmetic false a b) = decide (0 ≤ (a + b).toInt) := by
  rw [flip _ (by decide)]
  change (!condHolds 4#4 _) = _
  rw [add_mi hw, ← decide_not, decide_eq_decide]
  exact Int.not_lt

theorem add_vs : condHolds 6#4 (arithmetic false a b) = decide (BitVec.saddOverflow a b = true) := by
  rw [add_flags hw, (holds ..).2.2.2.2.2.2.1, decide_eq_decide]
  constructor
  · exact fun h => Classical.byContradiction fun n => h (BitVec.toInt_add_of_not_saddOverflow n)
  · intro h e
    have lo := (a + b).le_toInt
    have hi := BitVec.toInt_lt (x := a + b)
    simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq] at h
    omega

theorem add_vc : condHolds 7#4 (arithmetic false a b) = decide (¬BitVec.saddOverflow a b = true) := by
  rw [flip _ (by decide)]
  change (!condHolds 6#4 _) = _
  rw [add_vs hw, decide_not]

theorem add_hi : condHolds 8#4 (arithmetic false a b) = decide (a + b < a ∧ a + b ≠ 0) := by
  rw [add_flags hw, (holds ..).2.2.2.2.2.2.2.2.1, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]

theorem add_ls : condHolds 9#4 (arithmetic false a b) = decide (a ≤ a + b ∨ a + b = 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 8#4 _) = _
  rw [add_hi hw, ← decide_not, decide_eq_decide, Classical.not_and_iff_not_or_not,
    BitVec.not_lt, Classical.not_not]

theorem add_ge : condHolds 10#4 (arithmetic false a b) = decide (0 ≤ a.toInt + b.toInt) := by
  obtain ⟨p, two, la, ha⟩ := bounds hw a
  obtain ⟨q, two', lb, hb⟩ := bounds hw b
  rw [add_flags hw, (holds ..).2.2.2.2.2.2.2.2.2.2.1,
    signs (positive hw) _ _ (BitVec.toInt_add ..) (by omega) (by omega)]

theorem add_lt : condHolds 11#4 (arithmetic false a b) = decide (a.toInt + b.toInt < 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 10#4 _) = _
  rw [add_ge hw, ← decide_not, decide_eq_decide]
  exact Int.not_le

/-- The unbounded sum -2^w also leaves a zero result, but it sets V alone. -/
theorem add_gt : condHolds 12#4 (arithmetic false a b) = decide (0 < a.toInt + b.toInt) := by
  obtain ⟨p, two, la, ha⟩ := bounds hw a
  obtain ⟨q, two', lb, hb⟩ := bounds hw b
  have g := add_ge hw a b
  rw [add_flags hw, (holds ..).2.2.2.2.2.2.2.2.2.2.1] at g
  rw [add_flags hw, (holds ..).2.2.2.2.2.2.2.2.2.2.2.2.1, g, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, Ne]
  rw [← BitVec.toInt_inj, BitVec.toInt_add, show (0 : BitVec w).toInt = 0 by simp]
  have small : a.toInt + b.toInt < 2^w := by omega
  constructor
  · rintro ⟨nz, h⟩
    by_cases e : a.toInt + b.toInt = 0
    · exact absurd (by rw [e]; simp) nz
    · omega
  · refine fun h => ⟨fun z => ?_, by omega⟩
    have dvd := Int.dvd_of_bmod_eq_zero z
    rw [Int.natCast_pow] at dvd
    have := Int.le_of_dvd h dvd
    change (2 : Int)^w ≤ _ at this
    omega

theorem add_le : condHolds 13#4 (arithmetic false a b) = decide (a.toInt + b.toInt ≤ 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 12#4 _) = _
  rw [add_gt hw, ← decide_not, decide_eq_decide]
  exact Int.not_lt

end

/-! ## Test: TST and ANDS clear C and V -/

theorem logical_flags {w : Nat} (hw : Width w) (r : BitVec w) :
    logical r = packed r.msb (r == 0) false false := by
  have pair : packed r.msb (r == 0) false false =
      BitVec.ofBool r.msb +++ BitVec.ofBool (r == 0) +++ 0#2 := by
    generalize r.msb = n
    generalize (r == 0) = z
    revert n z
    decide
  rw [pair, ← zero]
  rcases hw with rfl | rfl
  · rw [← sign32]; rfl
  · rw [← IsaWitness.ModelIface.KitL1BitsM.nbit64]; rfl

section
variable {w : Nat} (hw : Width w) (r : BitVec w)
include hw

theorem and_eq : condHolds 0#4 (logical r) = decide (r = 0) := by
  rw [logical_flags hw, (holds ..).1, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

theorem and_ne : condHolds 1#4 (logical r) = decide (r ≠ 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 0#4 _) = _
  rw [and_eq hw, decide_not]

theorem and_hs : condHolds 2#4 (logical r) = decide False := by
  rw [logical_flags hw, (holds ..).2.2.1]; rfl

theorem and_lo : condHolds 3#4 (logical r) = decide True := by
  rw [logical_flags hw, (holds ..).2.2.2.1]; rfl

theorem and_mi : condHolds 4#4 (logical r) = decide (r.toInt < 0) := by
  rw [logical_flags hw, (holds ..).2.2.2.2.1, BitVec.msb_eq_toInt]

theorem and_pl : condHolds 5#4 (logical r) = decide (0 ≤ r.toInt) := by
  rw [flip _ (by decide)]
  change (!condHolds 4#4 _) = _
  rw [and_mi hw, ← decide_not, decide_eq_decide]
  exact Int.not_lt

theorem and_vs : condHolds 6#4 (logical r) = decide False := by
  rw [logical_flags hw, (holds ..).2.2.2.2.2.2.1]; rfl

theorem and_vc : condHolds 7#4 (logical r) = decide True := by
  rw [logical_flags hw, (holds ..).2.2.2.2.2.2.2.1]; rfl

theorem and_hi : condHolds 8#4 (logical r) = decide False := by
  rw [logical_flags hw, (holds ..).2.2.2.2.2.2.2.2.1]; rfl

theorem and_ls : condHolds 9#4 (logical r) = decide True := by
  rw [logical_flags hw, (holds ..).2.2.2.2.2.2.2.2.2.1]; rfl

theorem and_lt : condHolds 11#4 (logical r) = decide (r.toInt < 0) := by
  rw [logical_flags hw, (holds ..).2.2.2.2.2.2.2.2.2.2.2.1, BitVec.msb_eq_toInt]
  cases decide (r.toInt < 0) <;> rfl

theorem and_ge : condHolds 10#4 (logical r) = decide (0 ≤ r.toInt) := by
  rw [flip _ (by decide)]
  change (!condHolds 11#4 _) = _
  rw [and_lt hw, ← decide_not, decide_eq_decide]
  exact Int.not_lt

theorem and_gt : condHolds 12#4 (logical r) = decide (0 < r.toInt) := by
  rw [logical_flags hw, (holds ..).2.2.2.2.2.2.2.2.2.2.2.2.1, BitVec.msb_eq_toInt, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, Ne,
    ← BitVec.toInt_inj, beq_false, decide_eq_false_iff_not]
  rw [show (0 : BitVec w).toInt = 0 by simp]
  omega

theorem and_le : condHolds 13#4 (logical r) = decide (r.toInt ≤ 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 12#4 _) = _
  rw [and_gt hw, ← decide_not, decide_eq_decide]
  exact Int.not_lt

end

/-! ## Carry and borrow

ADCS and SBCS continue a wider sum. Their carry input is a condition on the lower half. -/

private theorem carryIn (p : Prop) [Decidable p] (fl : BitVec 4) (h : condHolds 2#4 fl = decide p) :
    Sail.BitVec.extractLsb fl 1 1 = BitVec.ofBool (decide p) := by
  rw [← h]
  exact (by decide +kernel : ∀ fl : BitVec 4,
    Sail.BitVec.extractLsb fl 1 1 = BitVec.ofBool (condHolds 2#4 fl)) fl

private theorem borrowIn (p : Prop) [Decidable p] (fl : BitVec 4) (h : condHolds 3#4 fl = decide p) :
    Sail.BitVec.extractLsb fl 1 1 = BitVec.ofBool (!decide p) := by
  rw [← h]
  exact (by decide +kernel : ∀ fl : BitVec 4,
    Sail.BitVec.extractLsb fl 1 1 = BitVec.ofBool (!condHolds 3#4 fl)) fl

section
variable {w : Nat} (hw : Width w) (a b : BitVec w) (p : Prop) [Decidable p]

-- Every condition takes the width argument, also where its proof does not need it.
set_option linter.unusedSectionVars false

/-- NZCV after adding a and b and a carry. -/
def carried : BitVec 4 :=
  packed (a + b + if p then 1 else 0).msb (a + b + (if p then 1 else 0) == 0)
    (decide (2^w ≤ a.toNat + b.toNat + if p then 1 else 0))
    (decide ((a + b + if p then 1 else 0).toInt ≠ a.toInt + b.toInt + if p then 1 else 0))

/-- NZCV after subtracting b and a borrow from a. -/
def borrowed : BitVec 4 :=
  packed (a - b - if p then 1 else 0).msb (a - b - (if p then 1 else 0) == 0)
    (decide (b.toNat + (if p then 1 else 0) ≤ a.toNat))
    (decide ((a - b - if p then 1 else 0).toInt ≠ a.toInt - b.toInt - if p then 1 else 0))

include hw

private theorem oneInt : (1 : BitVec w).toInt = 1 := by
  rcases hw with rfl | rfl <;> decide

theorem carried_flags : (ArmFull.Functions.AddWithCarry a b (BitVec.ofBool (decide p))).2 =
    carried a b p := by
  rw [sum_flags hw, carried]
  by_cases h : p
  · have one : (BitVec.ofBool (decide p)).setWidth w = 1 := by
      simp only [h, decide_true]
      rcases hw with rfl | rfl <;> decide
    rw [one]; simp [h]
  · simp [h]

theorem carried_value : (ArmFull.Functions.AddWithCarry a b (BitVec.ofBool (decide p))).1 =
    a + b + if p then 1 else 0 := by
  have sum (x y : BitVec w) (c : BitVec 1) :
      (ArmFull.Functions.AddWithCarry x y c).1 = x + y + c.setWidth w := by
    rcases hw with rfl | rfl
    · exact IsaWitness.ModelIface.KitL1BitsM.awc32 ..
    · exact IsaWitness.ModelIface.SvebCardVal.awc64 ..
  rw [sum]
  by_cases h : p
  · simp only [h, decide_true, ite_true]
    rcases hw with rfl | rfl <;> rfl
  · simp [h]

theorem borrowed_value : (ArmFull.Functions.AddWithCarry a (~~~b) (BitVec.ofBool (!decide p))).1 =
    a - b - if p then 1 else 0 := by
  rw [← decide_not, carried_value hw]
  have := b.isLt
  by_cases h : p <;> simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
    rcases hw with rfl | rfl <;> bv_omega

theorem borrowed_flags : (ArmFull.Functions.AddWithCarry a (~~~b) (BitVec.ofBool (!decide p))).2 =
    borrowed a b p := by
  have v := borrowed_value hw a b p
  rw [← decide_not] at v ⊢
  rw [carried_value hw] at v
  rw [carried_flags hw, carried, borrowed, v, notInt hw, BitVec.toNat_not]
  have := b.isLt
  congr 1
  · rw [decide_eq_decide]
    by_cases h : p <;> simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> omega
  · have e : a.toInt + (-b.toInt - 1) + (if ¬p then 1 else 0) = a.toInt - b.toInt - (if p then 1 else 0) := by
      by_cases h : p <;> simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> omega
    rw [e]

theorem adc_eq : condHolds 0#4 (carried a b p) = decide (a + b + (if p then 1 else 0) = 0) := by
  rw [carried, (holds ..).1, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

theorem adc_ne : condHolds 1#4 (carried a b p) = decide (a + b + (if p then 1 else 0) ≠ 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 0#4 _) = _
  rw [adc_eq hw, decide_not]

theorem adc_hs : condHolds 2#4 (carried a b p) =
    decide (2^w ≤ a.toNat + b.toNat + if p then 1 else 0) := by
  rw [carried, (holds ..).2.2.1]

theorem adc_lo : condHolds 3#4 (carried a b p) =
    decide (a.toNat + b.toNat + (if p then 1 else 0) < 2^w) := by
  rw [carried, (holds ..).2.2.2.1, ← decide_not, decide_eq_decide]
  exact Nat.not_le

theorem adc_mi : condHolds 4#4 (carried a b p) =
    decide ((a + b + if p then 1 else 0).toInt < 0) := by
  rw [carried, (holds ..).2.2.2.2.1, BitVec.msb_eq_toInt]

theorem adc_pl : condHolds 5#4 (carried a b p) =
    decide (0 ≤ (a + b + if p then 1 else 0).toInt) := by
  rw [flip _ (by decide)]
  change (!condHolds 4#4 _) = _
  rw [adc_mi hw, ← decide_not, decide_eq_decide]
  exact Int.not_lt

theorem adc_ge : condHolds 10#4 (carried a b p) =
    decide (0 ≤ a.toInt + b.toInt + if p then 1 else 0) := by
  obtain ⟨x, two, la, ha⟩ := bounds hw a
  obtain ⟨y, two', lb, hb⟩ := bounds hw b
  rw [carried, (holds ..).2.2.2.2.2.2.2.2.2.2.1]
  refine signs (positive hw) _ _ ?_ (by split <;> omega) (by split <;> omega)
  by_cases h : p
  · simp only [h, ite_true, BitVec.toInt_add, Int.bmod_add_bmod, oneInt hw]
  · simp [h, BitVec.toInt_add]

theorem adc_lt : condHolds 11#4 (carried a b p) =
    decide (a.toInt + b.toInt + (if p then 1 else 0) < 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 10#4 _) = _
  rw [adc_ge hw, ← decide_not, decide_eq_decide]
  exact Int.not_le

theorem sbc_eq : condHolds 0#4 (borrowed a b p) = decide (a - b - (if p then 1 else 0) = 0) := by
  rw [borrowed, (holds ..).1, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

theorem sbc_ne : condHolds 1#4 (borrowed a b p) = decide (a - b - (if p then 1 else 0) ≠ 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 0#4 _) = _
  rw [sbc_eq hw, decide_not]

theorem sbc_hs : condHolds 2#4 (borrowed a b p) =
    decide (b.toNat + (if p then 1 else 0) ≤ a.toNat) := by
  rw [borrowed, (holds ..).2.2.1]

theorem sbc_lo : condHolds 3#4 (borrowed a b p) =
    decide (a.toNat < b.toNat + if p then 1 else 0) := by
  rw [borrowed, (holds ..).2.2.2.1, ← decide_not, decide_eq_decide]
  exact Nat.not_le

theorem sbc_mi : condHolds 4#4 (borrowed a b p) =
    decide ((a - b - if p then 1 else 0).toInt < 0) := by
  rw [borrowed, (holds ..).2.2.2.2.1, BitVec.msb_eq_toInt]

theorem sbc_pl : condHolds 5#4 (borrowed a b p) =
    decide (0 ≤ (a - b - if p then 1 else 0).toInt) := by
  rw [flip _ (by decide)]
  change (!condHolds 4#4 _) = _
  rw [sbc_mi hw, ← decide_not, decide_eq_decide]
  exact Int.not_lt

theorem sbc_ge : condHolds 10#4 (borrowed a b p) =
    decide (b.toInt + (if p then 1 else 0) ≤ a.toInt) := by
  obtain ⟨x, two, la, ha⟩ := bounds hw a
  obtain ⟨y, two', lb, hb⟩ := bounds hw b
  rw [borrowed, (holds ..).2.2.2.2.2.2.2.2.2.2.1,
    signs (positive hw) _ _ ?_ (by split <;> omega) (by split <;> omega), decide_eq_decide]
  · omega
  by_cases h : p
  · simp only [h, ite_true, BitVec.toInt_sub, Int.bmod_sub_bmod, oneInt hw]
  · simp [h, BitVec.toInt_sub]

theorem sbc_lt : condHolds 11#4 (borrowed a b p) =
    decide (a.toInt < b.toInt + if p then 1 else 0) := by
  rw [flip _ (by decide)]
  change (!condHolds 10#4 _) = _
  rw [sbc_ge hw, ← decide_not, decide_eq_decide]
  exact Int.not_le

end

/-! ## Using a condition -/

section
variable {c d fl : BitVec 4} {p q : Prop} [Decidable p] [Decidable q]

theorem inverse (h : condHolds c fl = decide p) (hc : d.toNat < 14 ∧ d ^^^ 1#4 = c) :
    condHolds d fl = decide ¬p := by
  rw [flip d hc.1, hc.2, h, decide_not]

/-- A conditional comparison whose fallback flags fail the final condition. -/
theorem both {arm n : BitVec 4} (first : condHolds c fl = decide p)
    (second : condHolds d arm = decide q) (rest : condHolds d n = false) :
    condHolds d (if condHolds c fl then arm else n) = decide (p ∧ q) := by
  rw [first]
  by_cases h : p <;> simp [h, second, rest]

/-- Fallback flags that satisfy the final condition. The first condition is stated inverted. -/
theorem either {arm n : BitVec 4} (first : condHolds c fl = decide ¬p)
    (second : condHolds d arm = decide q) (rest : condHolds d n = true) :
    condHolds d (if condHolds c fl then arm else n) = decide (p ∨ q) := by
  rw [first]
  by_cases h : p <;> simp [h, second, rest]

theorem compare_eq (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) (imm sub : Bool)
    (x : Conditional.Operands) (fl : BitVec 4) :
    compareU imm sub x (snapRegs pc g sp fl) =
      if condHolds x.condition fl then
        if x.wide then arithmetic sub (operand g x.Rn)
          (if imm then x.rhs.setWidth 64 else operand g x.rhs)
        else arithmetic sub ((operand g x.Rn).setWidth 32)
          (if imm then x.rhs.setWidth 32 else (operand g x.rhs).setWidth 32)
      else x.fallback := by
  have regs : KitL1.gprVec (snapRegs pc g sp fl) = g := by
    ext i hi
    simp [KitL1.gprVec, snapRegs]
  have low (r : BitVec 5) : KitL1.rd32G r g = (operand g r).setWidth 32 := by
    rw [readW, BitVec.setWidth_eq_extractLsb' (by decide)]; rfl
  have cond : KitL1.holdsU x.condition (snapRegs pc g sp fl) = condHolds x.condition fl := rfl
  rw [compareU, regs, cond]
  change (if condHolds x.condition fl then
    if x.wide then arithmetic sub (KitL1.rd64G x.Rn g)
      (if imm then x.rhs.setWidth 64 else KitL1.rd64G x.rhs g)
    else arithmetic sub (KitL1.rd32G x.Rn g)
      (if imm then x.rhs.setWidth 32 else KitL1.rd32G x.rhs g)
    else x.fallback) = _
  simp only [readX, low]

variable (h : condHolds c fl = decide p) (a b : BitVec 64)
include h

theorem cselX : choose true false false c fl a b = if p then a else b := by
  simp [choose, h]; rfl

theorem csincX : choose true true false c fl a b = if p then a else b + 1 := by
  rw [selectX, h]; simp

theorem csinvX : choose true false true c fl a b = if p then a else ~~~b := by
  simp [choose, h]; rfl

theorem csnegX : choose true true true c fl a b = if p then a else -b := by
  simp [choose, h, KitL1.alter_csneg]

private theorem word (inc inv : Bool) : choose false inc inv c fl a b =
    BitVec.setWidth 64 (if p then a.setWidth 32 else Conditional.alter inc inv (b.setWidth 32)) := by
  have narrow (v : BitVec 64) : v.setWidth 32 = WordResult.low v :=
    BitVec.setWidth_eq_extractLsb' (by decide)
  simp only [narrow, choose, h, decide_eq_true_eq, Bool.false_eq_true, ite_false]
  rfl

theorem cselW : choose false false false c fl a b =
    BitVec.setWidth 64 (if p then a.setWidth 32 else b.setWidth 32) := word h a b ..

theorem csincW : choose false true false c fl a b =
    BitVec.setWidth 64 (if p then a.setWidth 32 else b.setWidth 32 + 1) := by
  rw [word h, KitL1.alter_csinc]

theorem csinvW : choose false false true c fl a b =
    BitVec.setWidth 64 (if p then a.setWidth 32 else ~~~(b.setWidth 32)) := word h a b ..

theorem csnegW : choose false true true c fl a b =
    BitVec.setWidth 64 (if p then a.setWidth 32 else -(b.setWidth 32)) := by
  rw [word h, KitL1.alter_csneg]

end

/-! CINC, CINV, CNEG, CSET and CSETM are encoded with the inverse of their condition. -/

section
variable {c d fl : BitVec 4} {p : Prop} [Decidable p]
  (h : condHolds c fl = decide p) (hc : d.toNat < 14 ∧ d ^^^ 1#4 = c) (a : BitVec 64)
include h hc

theorem cincX : choose true true false d fl a a = if p then a + 1 else a := by
  rw [csincX (inverse h hc), ite_not]

theorem cinvX : choose true false true d fl a a = if p then ~~~a else a := by
  rw [csinvX (inverse h hc), ite_not]

theorem cnegX : choose true true true d fl a a = if p then -a else a := by
  rw [csnegX (inverse h hc), ite_not]

theorem cincW : choose false true false d fl a a =
    BitVec.setWidth 64 (if p then a.setWidth 32 + 1 else a.setWidth 32) := by
  rw [csincW (inverse h hc), ite_not]

theorem cinvW : choose false false true d fl a a =
    BitVec.setWidth 64 (if p then ~~~(a.setWidth 32) else a.setWidth 32) := by
  rw [csinvW (inverse h hc), ite_not]

theorem cnegW : choose false true true d fl a a =
    BitVec.setWidth 64 (if p then -(a.setWidth 32) else a.setWidth 32) := by
  rw [csnegW (inverse h hc), ite_not]

theorem cset (wide : Bool) : choose wide true false d fl 0#64 0#64 = if p then 1#64 else 0#64 := by
  cases wide
  · rw [cincW h hc]; split <;> rfl
  · rw [cincX h hc]; split <;> rfl

theorem csetm (wide : Bool) : choose wide false true d fl 0#64 0#64 =
    if p then (if wide then 18446744073709551615#64 else 4294967295#64) else 0#64 := by
  cases wide
  · rw [cinvW h hc]; split <;> rfl
  · rw [cinvX h hc]; split <;> rfl

end

section
variable {fl : BitVec 4} {p : Prop} [Decidable p] (a b : BitVec 64)

private theorem narrow (v : BitVec 64) : WordResult.low v = v.setWidth 32 :=
  (BitVec.setWidth_eq_extractLsb' (by decide)).symm

theorem adcX (h : condHolds 2#4 fl = decide p) :
    carry true false a b fl = (a + b + (if p then 1 else 0), carried a b p) := by
  change ArmFull.Functions.AddWithCarry a b _ = _
  rw [carryIn p fl h]
  exact Prod.ext (carried_value (.inr rfl) ..) (carried_flags (.inr rfl) ..)

theorem sbcX (h : condHolds 3#4 fl = decide p) :
    carry true true a b fl = (a - b - (if p then 1 else 0), borrowed a b p) := by
  change ArmFull.Functions.AddWithCarry a (~~~b) _ = _
  rw [borrowIn p fl h]
  exact Prod.ext (borrowed_value (.inr rfl) ..) (borrowed_flags (.inr rfl) ..)

theorem adcW (h : condHolds 2#4 fl = decide p) :
    carry false false a b fl =
      (BitVec.setWidth 64 (a.setWidth 32 + b.setWidth 32 + if p then 1 else 0),
        carried (a.setWidth 32) (b.setWidth 32) p) := by
  change (BitVec.setWidth 64 (ArmFull.Functions.AddWithCarry (WordResult.low a) (WordResult.low b) _).1,
    (ArmFull.Functions.AddWithCarry (WordResult.low a) (WordResult.low b) _).2) = _
  rw [narrow, narrow, carryIn p fl h, carried_value (.inl rfl), carried_flags (.inl rfl)]

theorem sbcW (h : condHolds 3#4 fl = decide p) :
    carry false true a b fl =
      (BitVec.setWidth 64 (a.setWidth 32 - b.setWidth 32 - if p then 1 else 0),
        borrowed (a.setWidth 32) (b.setWidth 32) p) := by
  change (BitVec.setWidth 64 (ArmFull.Functions.AddWithCarry (WordResult.low a) (~~~WordResult.low b) _).1,
    (ArmFull.Functions.AddWithCarry (WordResult.low a) (~~~WordResult.low b) _).2) = _
  rw [narrow, narrow, borrowIn p fl h, borrowed_value (.inl rfl), borrowed_flags (.inl rfl)]

end

/-! ## Zero tests of a register -/

section
variable (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) {v : BitVec 64}
  (h : g[r.toNat] = v)
include h

theorem cbzX : cbzIsZero 1#1 r g = decide (v = 0#64) := by
  rw [Loop.zero64 g r hr rfl, h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
    ← BitVec.toNat_inj]
  rfl

theorem cbzW : cbzIsZero 0#1 r g = decide (v.setWidth 32 = 0#32) := by
  rw [Loop.zero32 g r hr rfl, h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
    ← BitVec.toNat_inj]
  rfl

theorem cbnzX : (!cbzIsZero 1#1 r g) = decide (v ≠ 0#64) := by
  rw [cbzX g r hr h, decide_not]

theorem cbnzW : (!cbzIsZero 0#1 r g) = decide (v.setWidth 32 ≠ 0#32) := by
  rw [cbzW g r hr h, decide_not]

end

/-! ## Extended register operands -/

private theorem slice {w l s : Nat} (_ : l + s ≤ w) (v : BitVec w) :
    BitVec.setWidth w (v.extractLsb' 0 l +++ 0#s) = ((v.setWidth l).setWidth w) <<< s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < s
  · simp [h]
  · simp [h, show i - s < w by omega]

private theorem signSlice {w l s : Nat} (fit : l + s ≤ w) (pos : 0 < l) (v : BitVec w) :
    BitVec.signExtend w (v.extractLsb' 0 l +++ 0#s) = ((v.setWidth l).signExtend w) <<< s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have top : (v.extractLsb' 0 l +++ 0#s).msb = (v.setWidth l).msb := by
    simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, Nat.zero_add]
    rw [show l + s - 1 - s = l - 1 by omega]
    simp [show ¬l + s - 1 < s by omega]
  simp only [BitVec.getLsbD_signExtend, top, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and, Nat.zero_add]
  by_cases h : i < s
  · simp [h, show i < l + s by omega]
  · by_cases k : i < l + s
    · simp [h, k, show i - s < w by omega, show i - s < l by omega]
    · simp [h, k, show i - s < w by omega, show ¬i - s < l by omega]

private theorem whole {w s : Nat} (_ : s ≤ w) (v : BitVec w) :
    BitVec.setWidth w (v.extractLsb' 0 (w - s) +++ 0#s) = v <<< s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < s
  · simp [h]
  · simp [h, show i - s < w - s by omega]

private theorem small {s : Nat} (h : s ≤ 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega

section
variable {w s : Nat} (hw : Width w) (hs : s ≤ 4) (v : BitVec w)
include hw hs

theorem uxtb : AddSubExtend.regValue (AddSubExtend.kind 0) s v =
    ((v.setWidth 8).setWidth w) <<< s := by
  rw [← slice (by rcases hw with rfl | rfl <;> omega)]
  rcases hw with rfl | rfl <;> rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem uxth : AddSubExtend.regValue (AddSubExtend.kind 1) s v =
    ((v.setWidth 16).setWidth w) <<< s := by
  rw [← slice (by rcases hw with rfl | rfl <;> omega)]
  rcases hw with rfl | rfl <;> rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sxtb : AddSubExtend.regValue (AddSubExtend.kind 4) s v =
    ((v.setWidth 8).signExtend w) <<< s := by
  rw [← signSlice (by rcases hw with rfl | rfl <;> omega) (by decide)]
  rcases hw with rfl | rfl <;> rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sxth : AddSubExtend.regValue (AddSubExtend.kind 5) s v =
    ((v.setWidth 16).signExtend w) <<< s := by
  rw [← signSlice (by rcases hw with rfl | rfl <;> omega) (by decide)]
  rcases hw with rfl | rfl <;> rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl

end

section
variable {s : Nat} (hs : s ≤ 4)
include hs

theorem uxtw (v : BitVec 64) : AddSubExtend.regValue (AddSubExtend.kind 2) s v =
    ((v.setWidth 32).setWidth 64) <<< s := by
  rw [← slice (by omega)]
  rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sxtw (v : BitVec 64) : AddSubExtend.regValue (AddSubExtend.kind 6) s v =
    ((v.setWidth 32).signExtend 64) <<< s := by
  rw [← signSlice (by omega) (by decide)]
  rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The remaining extensions keep the whole register. -/
theorem lslX (v : BitVec 64) (k : BitVec 3) (hk : k = 3 ∨ k = 7) :
    AddSubExtend.regValue (AddSubExtend.kind k) s v = v <<< s := by
  rw [← whole (by omega)]
  rcases hk with rfl | rfl
  · rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases small hs with rfl | rfl | rfl | rfl | rfl <;> exact BitVec.signExtend_eq_setWidth_of_le _ (by decide)

theorem lslW (v : BitVec 32) (k : BitVec 3) (hk : k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) :
    AddSubExtend.regValue (AddSubExtend.kind k) s v = v <<< s := by
  rw [← whole (by omega)]
  rcases hk with rfl | rfl | rfl | rfl
  · rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases small hs with rfl | rfl | rfl | rfl | rfl <;> exact BitVec.signExtend_eq_setWidth_of_le _ (by decide)
  · rcases small hs with rfl | rfl | rfl | rfl | rfl <;> exact BitVec.signExtend_eq_setWidth_of_le _ (by decide)

end

/-! ## Value goals

Rewriting rules for the equation between the computed value and an author's model. -/

theorem lowWord (v : BitVec 64) : v.extractLsb' 0 32 = v.setWidth 32 :=
  (BitVec.setWidth_eq_extractLsb' (by decide)).symm

theorem lowValue (v : BitVec 64) : WordResult.low v = v.setWidth 32 := lowWord v

theorem lowPart {w : Nat} (n : Nat) (h : n ≤ w) (v : BitVec w) : v.extractLsb' 0 n = v.setWidth n :=
  (BitVec.setWidth_eq_extractLsb' h).symm

private theorem mask {w : Nat} (n : Nat) (h : n ≤ w) (v : BitVec w) :
    v &&& BitVec.ofNat w (2^n - 1) = (v.setWidth n).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  have small : 2^n - 1 < 2^w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    have := Nat.two_pow_pos n
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) v.isLt)).symm

theorem maskByte {w : Nat} (h : 8 ≤ w) (v : BitVec w) : v &&& 255#w = (v.setWidth 8).setWidth w :=
  mask 8 h v

theorem maskHalf {w : Nat} (h : 16 ≤ w) (v : BitVec w) :
    v &&& 65535#w = (v.setWidth 16).setWidth w := mask 16 h v

theorem lowExtend (v : BitVec 32) : (v.signExtend 64).setWidth 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    ite_true, show i < 64 by omega]

theorem lowSub (x y : BitVec 64) :
    (x - y).setWidth 32 = x.setWidth 32 - y.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have := y.isLt
  omega

/-- Shifting out all but the sign bit. -/
theorem signFill {w : Nat} (x : BitVec w) (n : Nat) (h : n + 1 = w) :
    x.sshiftRight n = if x.toInt < 0 then BitVec.allOnes w else 0#w := by
  subst h
  have neg : x.toInt < 0 ↔ x.msb = true := by
    rw [BitVec.msb_eq_toInt, decide_eq_true_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases s : x.toInt < 0
  · have m := neg.mp s
    have top : x.getLsbD n = true := by rw [← m, BitVec.msb_eq_getLsbD_last]; rfl
    by_cases z : i = 0
    · simp [s, z, top]
    · simp [s, m, hi, show ¬n + i < n + 1 by omega, show ¬n + 1 ≤ i by omega]
  · have m : x.msb = false := Bool.eq_false_iff.mpr (fun c => s (neg.mpr c))
    have top : x.getLsbD n = false := by rw [← m, BitVec.msb_eq_getLsbD_last]; rfl
    by_cases z : i = 0
    · subst z; simpa [s] using top
    · simp [s, m, show ¬n + i < n + 1 by omega]

private theorem half (a b i j : Nat) (hi : i < 2) (hj : j < 2) :
    (2 * a + i) ^^^ (2 * b + j) = 2 * (a ^^^ b) + (i ^^^ j) ∧
    (2 * a + i) &&& (2 * b + j) = 2 * (a &&& b) + (i &&& j) := by
  have hx : i ^^^ j < 2 := Nat.xor_lt_two_pow (n := 1) hi hj
  have ha : i &&& j < 2 := Nat.lt_of_le_of_lt Nat.and_le_left hi
  constructor
  · have d := Nat.xor_div_two (a := 2 * a + i) (b := 2 * b + j)
    have m := Nat.xor_mod_two_pow (a := 2 * a + i) (b := 2 * b + j) (n := 1)
    simp only [Nat.pow_one, show (2 * a + i) / 2 = a by omega, show (2 * b + j) / 2 = b by omega,
      show (2 * a + i) % 2 = i by omega, show (2 * b + j) % 2 = j by omega] at d m
    omega
  · have d := Nat.and_div_two (a := 2 * a + i) (b := 2 * b + j)
    have m := Nat.and_mod_two_pow (a := 2 * a + i) (b := 2 * b + j) (n := 1)
    simp only [Nat.pow_one, show (2 * a + i) / 2 = a by omega, show (2 * b + j) / 2 = b by omega,
      show (2 * a + i) % 2 = i by omega, show (2 * b + j) % 2 = j by omega] at d m
    omega

private theorem oneBitNat (n : Nat) : 0 < n → (n - 1 < n ^^^ (n - 1) ↔ n &&& (n - 1) = 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 0 := ⟨n / 2, by omega⟩
      have r := ih m (by omega) (by omega)
      rw [show 2 * m + 0 - 1 = 2 * (m - 1) + 1 by omega,
        (half m (m-1) 0 1 (by decide) (by decide)).1, (half m (m-1) 0 1 (by decide) (by decide)).2]
      simp only [Nat.zero_xor, Nat.zero_and]
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      rw [show 2 * m + 1 - 1 = 2 * m + 0 by omega,
        (half m m 1 0 (by decide) (by decide)).1, (half m m 1 0 (by decide) (by decide)).2]
      simp only [Nat.xor_self, Nat.and_self, Nat.xor_zero, Nat.and_zero]
      omega

/-- Compilers test for a single set bit with one unsigned comparison. -/
theorem oneBit {w : Nat} (x : BitVec w) :
    x - 1#w < x ^^^ (x - 1#w) ↔ x ≠ 0#w ∧ x &&& (x - 1#w) = 0#w := by
  by_cases z : x = 0#w
  · subst z
    simp
  · have pos : 0 < x.toNat := by
      apply Nat.pos_of_ne_zero
      exact fun c => z (BitVec.eq_of_toNat_eq (by simpa using c))
    have hw : 1 < 2^w := by have := x.isLt; omega
    have pred : (x - 1#w).toNat = x.toNat - 1 := by
      have := x.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show 2^w - 1 + x.toNat = (x.toNat - 1) + 2^w by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.lt_def, BitVec.toNat_xor, ← BitVec.toNat_inj (x := x &&& _), BitVec.toNat_and,
      pred, oneBitNat _ pos]
    simp [z]

end CertiFFI.Card.Entry.CallSafety.CompareValue
end
