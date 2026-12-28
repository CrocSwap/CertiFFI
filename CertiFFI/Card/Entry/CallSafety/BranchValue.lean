/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.Finish
public import CertiFFI.Card.Walk.OpStepBranch

/-! Join the blocks of a function without loops.

Each block has one theorem: from its first instruction the code runs to the return, in a number
of steps and with a value that depend only on the registers read later. A branch picks one of two
such theorems, so the proof grows with the blocks and not with the paths. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.BranchValue
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

/-- The rest of the function from `u`: exactly `n` recorded steps to the return, then `R a`. -/
def Ends {α : Type} (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop)
    (R : α → State → Prop) (n : Nat) (u : State) (a : α) : Prop :=
  ∃ dst, Run E n u dst ∧ Recorded plan E scope n u dst ∧ dst.regs._PC = E.ret ∧ R a dst

/-- Put a finished segment in front of the rest. The caller shows that the counts add up and that
the rest computes the same value, usually under the condition of the branch just taken. -/
theorem Ends.after {α : Type} {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {R : α → State → Prop} {k m n : Nat} {u v : State} {a b : α}
    (rest : Ends plan E scope R m v a) (run : Run E k u v) (log : Recorded plan E scope k u v)
    (count : k + m = n) (value : a = b) : Ends plan E scope R n u b := by
  subst count value
  obtain ⟨dst, tail, tailLog, stop, post⟩ := rest
  exact ⟨dst, run.append tail, log.append tailLog, stop, post⟩

theorem nothing {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {u : State} :
    Recorded plan E scope 0 u u :=
  ⟨SysRun.refl E u, fun _ k => ⟨[], [k], [], .nil _ _, rfl, fun _ mem => by cases mem⟩⟩

/-! ## Tests of one bit

TBZ and TBNZ test a mask with one bit, or the sign if it is the top bit of the value. -/

private theorem masked {w : Nat} (x m : BitVec w) (k : Nat) (hk : k < w)
    (hm : m = BitVec.twoPow w k) : (!x.getLsbD k) = decide (x &&& m = 0#w) := by
  subst hm
  rw [BitVec.and_twoPow]
  have big : BitVec.twoPow w k ≠ 0#w := by
    intro c
    have := congrArg (fun z => z.getLsbD k) c
    simp [hk] at this
  cases x.getLsbD k <;> simp [big]

private theorem top {w : Nat} (x : BitVec w) (k : Nat) (hk : k + 1 = w) :
    (!x.getLsbD k) = decide (0 ≤ x.toInt) := by
  subst hk
  have h : x.getLsbD k = x.msb := by rw [BitVec.msb_eq_getLsbD_last]; rfl
  rw [h, BitVec.msb_eq_toInt, ← decide_not, decide_eq_decide]
  omega

private theorem oneBit {w : Nat} (x : BitVec w) (k : Nat) :
    (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access x k]) == 0#1) = !x.getLsbD k := by
  unfold Sail.BitVec.join1 Sail.BitVec.access
  have bit : x[k]! = x.getLsbD k := by
    by_cases hk : k < w
    · rw [getElem!_pos x k hk, BitVec.getLsbD_eq_getElem hk]
    · rw [getElem!_neg x k hk, BitVec.getLsbD_of_ge x k (Nat.le_of_not_lt hk)]
      rfl
  rw [bit]
  cases x.getLsbD k <;> decide

private theorem flipped {b : Bool} {p q : Prop} [Decidable p] [Decidable q]
    (h : b = decide p) (e : q ↔ ¬p) : (!b) = decide q := by
  rw [h, ← decide_not, decide_eq_decide, e]

private theorem low (v : BitVec 64) (b : BitVec 5) :
    v.getLsbD b.toNat = (v.setWidth 32).getLsbD b.toNat := by
  rw [BitVec.getLsbD_setWidth, decide_eq_true b.isLt, Bool.true_and]

section
variable (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) {v : BitVec 64}
  (h : g[r.toNat] = v) (b : BitVec 5)
include h

private theorem operand : Branch.Compare.gprValue r.toNat (IsaWitness.Release.Export.KitL1.onGpr g) = v := by
  unfold Branch.Compare.gprValue IsaWitness.Release.Export.KitL1.onGpr
  simp only [hr, ↓reduceDIte]
  exact h

private theorem readX : tbzIsZero 1#1 b r g = !v.getLsbD (32 + b.toNat) := by
  unfold tbzIsZero Branch.Compare.operand Branch.BitTest.bitMatches Branch.BitTest.position
  rw [operand g r hr h, show (1#1 +++ b).toNat = 32 + b.toNat by revert b; decide +kernel]
  change (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access
    (BitVec.setWidth 64 v) (32 + b.toNat)]) == 0#1) = _
  rw [oneBit, BitVec.setWidth_eq]

private theorem readW : tbzIsZero 0#1 b r g = !v.getLsbD b.toNat := by
  unfold tbzIsZero Branch.Compare.operand Branch.BitTest.bitMatches Branch.BitTest.position
  rw [operand g r hr h, show (0#1 +++ b).toNat = b.toNat by revert b; decide +kernel]
  change (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access
    (BitVec.setWidth 32 v) b.toNat]) == 0#1) = _
  rw [oneBit, BitVec.getLsbD_setWidth, decide_eq_true b.isLt, Bool.true_and]

theorem bitXClear {m : BitVec 64} (hm : m = BitVec.twoPow 64 (32 + b.toNat)) :
    tbzIsZero 1#1 b r g = decide (v &&& m = 0#64) := by
  rw [readX g r hr h, masked v m _ (by omega) hm]

theorem bitXSet {m : BitVec 64} (hm : m = BitVec.twoPow 64 (32 + b.toNat)) :
    (!tbzIsZero 1#1 b r g) = decide (v &&& m ≠ 0#64) :=
  flipped (bitXClear g r hr h b hm) Iff.rfl

theorem bitLClear {m : BitVec 64} (hm : m = BitVec.twoPow 64 b.toNat) :
    tbzIsZero 0#1 b r g = decide (v &&& m = 0#64) := by
  rw [readW g r hr h, masked v m _ (by omega) hm]

theorem bitLSet {m : BitVec 64} (hm : m = BitVec.twoPow 64 b.toNat) :
    (!tbzIsZero 0#1 b r g) = decide (v &&& m ≠ 0#64) :=
  flipped (bitLClear g r hr h b hm) Iff.rfl

theorem bitWClear {m : BitVec 32} (hm : m = BitVec.twoPow 32 b.toNat) :
    tbzIsZero 0#1 b r g = decide (v.setWidth 32 &&& m = 0#32) := by
  rw [readW g r hr h, low v b, masked (v.setWidth 32) m _ b.isLt hm]

theorem bitWSet {m : BitVec 32} (hm : m = BitVec.twoPow 32 b.toNat) :
    (!tbzIsZero 0#1 b r g) = decide (v.setWidth 32 &&& m ≠ 0#32) :=
  flipped (bitWClear g r hr h b hm) Iff.rfl

theorem signXClear (hb : b = 31#5) : tbzIsZero 1#1 b r g = decide (0 ≤ v.toInt) := by
  subst hb
  rw [readX g r hr h, top v (32 + (31#5).toNat) rfl]

theorem signXSet (hb : b = 31#5) : (!tbzIsZero 1#1 b r g) = decide (v.toInt < 0) :=
  flipped (signXClear g r hr h b hb) (by omega)

theorem signWClear (hb : b = 31#5) :
    tbzIsZero 0#1 b r g = decide (0 ≤ (v.setWidth 32).toInt) := by
  subst hb
  rw [readW g r hr h, low v, top (v.setWidth 32) (31#5).toNat rfl]

theorem signWSet (hb : b = 31#5) :
    (!tbzIsZero 0#1 b r g) = decide ((v.setWidth 32).toInt < 0) :=
  flipped (signWClear g r hr h b hb) (by omega)

end

/-! ## Value goals

Bits as arithmetic, so that `x &&& 1`, `x % 2`, `x[0]` and a shifted top bit are the same to
`omega`. -/

private theorem maskBit {w : Nat} (x m : BitVec w) (h : m.toNat = 2 ^ m.toNat.log2) :
    (x &&& m).toNat = x.toNat / m.toNat % 2 * m.toNat := by
  generalize m.toNat.log2 = k at h
  have hk : k < w := (Nat.pow_lt_pow_iff_right (by decide)).mp (h ▸ m.isLt)
  have e : m = BitVec.twoPow w k := by
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (h ▸ m.isLt)]
  rw [h, e, BitVec.and_twoPow, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (x.toNat / 2 ^ k) (show 0 < 2 by decide)
  by_cases c : x.toNat / 2 ^ k % 2 = 1
  · simp only [c, decide_true, if_true, Nat.one_mul]
    rw [← e, h]
  · simp [show x.toNat / 2 ^ k % 2 = 0 by omega]

private theorem maskLow {w : Nat} (x m : BitVec w) (h : m.toNat + 1 = 2 ^ (m.toNat + 1).log2) :
    (x &&& m).toNat = x.toNat % (m.toNat + 1) := by
  rw [BitVec.toNat_and]
  generalize (m.toNat + 1).log2 = k at h
  rw [h, show m.toNat = 2 ^ k - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]

/-- A constant mask with one bit, or with a run of low bits, is a remainder. The conditions
compare literals, which `simp` decides. -/
theorem maskValue {w : Nat} (x : BitVec w) (n : Nat) :
    (x &&& BitVec.ofNat w n).toNat =
      if n < 2 ^ w then
        if n = 2 ^ n.log2 then x.toNat / n % 2 * n
        else if n + 1 = 2 ^ (n + 1).log2 then x.toNat % (n + 1) else x.toNat &&& n
      else x.toNat &&& (n % 2 ^ w) := by
  by_cases small : n < 2 ^ w
  · have e : (BitVec.ofNat w n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    rw [ite_eq_left small]
    by_cases one : n = 2 ^ n.log2
    · rw [ite_eq_left one]
      have h := maskBit x (BitVec.ofNat w n) (by rw [e]; exact one)
      rwa [e] at h
    · rw [ite_eq_right one]
      by_cases run : n + 1 = 2 ^ (n + 1).log2
      · rw [ite_eq_left run]
        have h := maskLow x (BitVec.ofNat w n) (by rw [e]; exact run)
        rwa [e] at h
      · rw [ite_eq_right run, BitVec.toNat_and, e]
  · rw [ite_eq_right small, BitVec.toNat_and, BitVec.toNat_ofNat]

/-- A test of low bits of a register is the same test of the narrow argument in it. -/
theorem lowTest (n : Nat) (x : BitVec 64) (c : Nat) (wide : n ≤ 64) (small : c < 2 ^ n) :
    (x &&& BitVec.ofNat 64 c = 0#64) = (x.setWidth n &&& BitVec.ofNat n c = 0#n) := by
  have big : c < 2 ^ 64 := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) wide)
  have same : (x &&& BitVec.ofNat 64 c).toNat = (x.setWidth n &&& BitVec.ofNat n c).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt big, Nat.mod_eq_of_lt small]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · simp [hi]
    · have none : c.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      simp [none]
  apply propext
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, same]
  simp

/-- A 64-bit shift reads the low six bits of its count, also from the low half of a register. -/
theorem lowCount (x : BitVec 64) : x.toNat % 64 = (x.setWidth 32).toNat % 64 := by
  rw [BitVec.toNat_setWidth]
  omega

theorem getBit {w : Nat} (x : BitVec w) (k : Nat) (h : k < w) :
    x[k] = decide (x.toNat / 2 ^ k % 2 = 1) := by
  rw [← BitVec.getLsbD_eq_getElem h, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]

/-- UBFX is a shift and a mask. The encoding rotates instead of shifting. -/
theorem fieldValue {w : Nat} (x : BitVec w) (r n : Nat) (h : n < 2 ^ (w - r)) :
    x.rotateRight r &&& BitVec.ofNat w n = (x >>> r) &&& BitVec.ofNat w n := by
  by_cases hr : r < w
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    by_cases c : i < w - r
    · rw [BitVec.getLsbD_rotateRight_of_lt hr, BitVec.getLsbD_ushiftRight]
      simp [c]
    · have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
        (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_lt c)))
      simp [this]
  · have z : n = 0 := by
      rw [show w - r = 0 by omega] at h
      omega
    subst z
    simp

/-- Compilers also select the amount and subtract or add it in any case. -/
theorem subIf {w : Nat} (p : Prop) [Decidable p] (x a : BitVec w) :
    x - (if p then a else 0#w) = if p then x - a else x := by
  split
  · rfl
  · exact BitVec.sub_zero x

theorem addIf {w : Nat} (p : Prop) [Decidable p] (x a : BitVec w) :
    x + (if p then a else 0#w) = if p then x + a else x := by
  split
  · rfl
  · exact BitVec.add_zero x

/-- Compilers test for a few small constants with one bit of a constant word. -/
theorem shiftedOne {w : Nat} (m : BitVec w) (n : Nat) :
    (1#w <<< n) &&& m = 0#w ↔ ¬m.toNat.testBit n = true := by
  constructor
  · intro e c
    have hn : n < w := by
      apply Classical.byContradiction
      intro big
      rw [BitVec.testBit_toNat, BitVec.getLsbD_of_ge m n (Nat.le_of_not_lt big)] at c
      cases c
    have b := congrArg (fun z => z.getLsbD n) e
    rw [BitVec.testBit_toNat] at c
    rw [BitVec.getLsbD_eq_getElem hn] at c
    simp [hn] at b
    rw [b] at c
    cases c
  · intro c
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.testBit_toNat] at c
    by_cases e : i = n
    · subst e
      simp [c]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, BitVec.getLsbD_zero]
      by_cases l : i < n
      · simp [l]
      · simp [show i - n ≠ 0 by omega]

theorem shiftedMask {w : Nat} (m : BitVec w) (n : Nat) :
    (m >>> n) &&& 1#w = 0#w ↔ ¬m.toNat.testBit n = true := by
  rw [BitVec.testBit_toNat]
  constructor
  · intro e c
    have hw : 0 < w := by
      apply Nat.pos_of_ne_zero
      intro z
      subst z
      rw [BitVec.getLsbD_of_ge m n (Nat.zero_le n)] at c
      cases c
    have b := congrArg (fun z => z.getLsbD 0) e
    simp [c, hw] at b
  · intro c
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases e : i = 0
    · subst e
      simp [c]
    · simp [e, BitVec.getLsbD_one]

/-- List the bits of a constant from the top. -/
theorem listBits (m n : Nat) (h : m ≠ 0) :
    m.testBit n = true ↔ n = m.log2 ∨ (m - 2 ^ m.log2).testBit n = true := by
  have lo : 2 ^ m.log2 ≤ m := Nat.log2_self_le h
  have hi : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  generalize m.log2 = k at *
  have rest : m - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hi; omega
  have e : m = 2 ^ k + (m - 2 ^ k) := by omega
  by_cases c : n = k
  · subst c
    simp only [true_or, iff_true]
    rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow rest]
    rfl
  · simp only [c, false_or]
    rw [Bool.coe_iff_coe]
    conv => lhs; rw [e]
    by_cases l : n < k
    · exact Nat.testBit_two_pow_add_gt l _
    · have big : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      have small : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← e, Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

end CertiFFI.Card.Entry.CallSafety.BranchValue
end
