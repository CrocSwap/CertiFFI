/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopEnd
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Entry.CallSafety.ByteAccess
public import CertiFFI.Card.Entry.AccessSpan
public import CertiFFI.Card.Walk.Uxtx

/-! Registers of a loop over arrays as functions of the visit, and data tests
at the element width. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Exit
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

/-! ### Addresses and counts -/

/-- Address of element `i` of an array with `w`-byte elements. -/
def elem (w : Nat) (p : BitVec 64) (i : Nat) : BitVec 64 := p + BitVec.ofNat 64 (w * i)

theorem elem_zero (w : Nat) (p : BitVec 64) : p = elem w p 0 := by simp [elem]

theorem elem_next (w : Nat) (p : BitVec 64) (i : Nat) :
    elem w p i + BitVec.ofNat 64 w = elem w p (i+1) := by
  rw [elem, elem, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

theorem elem_use (w : Nat) (p : BitVec 64) (i a : Nat) (off : Int) (h : ((w * a : Nat) : Int) + off = 0) :
    elem w p (i+a) + BitVec.ofInt 64 off = elem w p i := by
  rw [elem, elem, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofInt_natCast (n := w * a), ← BitVec.ofInt_add, h]
  simp

theorem elem_index (w k : Nat) (p : BitVec 64) (i : Nat) (h : w = 2^k) :
    p + (BitVec.ofNat 64 i <<< k) = elem w p i := by
  subst w
  unfold elem
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_mul_mod, Nat.mul_comm]

theorem elem_plain (p : BitVec 64) (i : Nat) : p + BitVec.ofNat 64 i = elem 1 p i := by
  rw [elem, Nat.one_mul]

theorem elem_toNat {w n i : Nat} {p : BitVec 64} (low : p.toNat + w * n ≤ 2^55) (hi : i ≤ n) :
    (elem w p i).toNat = p.toNat + w * i := by
  have := Nat.mul_le_mul_left w hi
  rw [elem, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem elem_span {P : BitVec 64 → Prop} {w n i : Nat} {p : BitVec 64}
    (h : CertiFFI.Card.Interrupt.SpanAt P p (w * n) w) (hi : i < n) :
    CertiFFI.Card.Interrupt.SpanAt P (elem w p i) w w :=
  h.subspan (w * i) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left w hi) rfl
    (Nat.dvd_refl w) (Nat.dvd_mul_right w i)

theorem index_toNat {n i : Nat} (hn : n < 2^64) (hi : i ≤ n) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat]
  omega

theorem index_next (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) :=
  (BitVec.ofNat_add i 1).symm

theorem remain_next {n i : Nat} (hi : i < n) :
    BitVec.ofNat 64 (n - i) - 1#64 = BitVec.ofNat 64 (n - (i+1)) := by
  rw [show n - i = (n - (i+1)) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem ofCount {r : BitVec 64} {n : Nat} (h : r.toNat = n) : r = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem scaled {k rm : Nat} {opt : BitVec 3} {g : Vector (BitVec 64) 31} {v : BitVec 64}
    (hr : rm < 31) (hk : k ≤ 4) (ho : opt = 3#3) (eq : g[rm] = v) :
    regOffsetG (BitVec.ofNat 5 rm) opt k g = v <<< k := by
  subst ho
  have same : (BitVec.ofNat 5 rm).toNat = rm := by rw [BitVec.toNat_ofNat]; omega
  have h := CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx
    (BitVec.ofNat 5 rm) k hk (KitL1.onGpr g)
  refine Eq.trans h ?_
  change KitL1.rd64G (BitVec.ofNat 5 rm) g <<< k = _
  rw [WordResult.read64 g _ (by omega)]
  simp only [same, eq]

/-! ### Data at its own width -/

theorem lowWide (a : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := a.isLt
  omega

theorem low32 (v : BitVec 64) : v.extractLsb' 0 32 = BitVec.setWidth 32 v :=
  (BitVec.setWidth_eq_extractLsb' (by decide)).symm

theorem twice {w : Nat} (x : BitVec w) (h : w ≤ 32) :
    BitVec.setWidth 64 x = BitVec.setWidth 64 (BitVec.setWidth 32 x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  omega

/-- A mask of the low bits of an argument register selects the declared value. -/
theorem keyMask (v : BitVec 64) (w : Nat) (hw : w ≤ 32) :
    BitVec.setWidth 32 v &&& BitVec.ofNat 32 (2^w - 1) = BitVec.setWidth 32 (v.extractLsb' 0 w) := by
  apply BitVec.eq_of_toNat_eq
  have p := Nat.pow_le_pow_right (show 0 < 2 by decide) hw
  have pos := Nat.two_pow_pos w
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt (show 2^w - 1 < 2^32 by omega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]
  have := Nat.mod_lt v.toNat pos
  omega

variable {w v : Nat} {x y : BitVec w}

private theorem wideNat (h : w ≤ v) (x : BitVec w) : (BitVec.setWidth v x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)

theorem eqWide (h : w ≤ v) (x y : BitVec w) :
    (BitVec.setWidth v x == BitVec.setWidth v y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, wideNat h, wideNat h, BitVec.toNat_inj]

theorem leWide (h : w ≤ v) (x y : BitVec w) :
    decide (BitVec.setWidth v x ≤ BitVec.setWidth v y) = decide (x ≤ y) := by
  simp only [BitVec.le_def, wideNat h]

theorem ltWide (h : w ≤ v) (x y : BitVec w) :
    decide (BitVec.setWidth v x < BitVec.setWidth v y) = decide (x < y) := by
  simp only [BitVec.lt_def, wideNat h]

/-- A zero difference is equality. -/
theorem eqDiff (x y : BitVec w) : (x - y == 0#w) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [BitVec.sub_add_cancel] using this
  · intro h
    rw [h, BitVec.sub_self]

theorem notLe (x y : BitVec w) : (!decide (x ≤ y)) = decide (y < x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.le_def,
    BitVec.lt_def]
  omega

theorem notLt (x y : BitVec w) : (!decide (x < y)) = decide (y ≤ x) := by
  rw [← notLe, Bool.not_not]

/-! ### Conditions after a comparison -/

open FlagValue (arithmetic)

theorem eq32 (a b : BitVec 32) : condHolds 0#4 (arithmetic true a b) = (a == b) := FlagValue.eq32 a b
theorem eq64 (a b : BitVec 64) : condHolds 0#4 (arithmetic true a b) = (a == b) := FlagValue.eq64 a b
theorem ne32 (a b : BitVec 32) : condHolds 1#4 (arithmetic true a b) = (a != b) := by
  rw [FlagValue.ne, FlagValue.eq32]; rfl
theorem ne64 (a b : BitVec 64) : condHolds 1#4 (arithmetic true a b) = (a != b) := by
  rw [FlagValue.ne, FlagValue.eq64]; rfl
theorem hs32 (a b : BitVec 32) : condHolds 2#4 (arithmetic true a b) = decide (b ≤ a) :=
  FlagValue.hs32 a b
theorem hs64 (a b : BitVec 64) : condHolds 2#4 (arithmetic true a b) = decide (b ≤ a) :=
  FlagValue.hs64 a b

private theorem inverse (fl : BitVec 4) : condHolds 3#4 fl = !condHolds 2#4 fl := by rfl

theorem lo32 (a b : BitVec 32) : condHolds 3#4 (arithmetic true a b) = decide (a < b) := by
  rw [inverse, hs32, notLe]
theorem lo64 (a b : BitVec 64) : condHolds 3#4 (arithmetic true a b) = decide (a < b) := by
  rw [inverse, hs64, notLe]
theorem hi32 (a b : BitVec 32) : condHolds 8#4 (arithmetic true a b) = decide (b < a) :=
  FlagValue.hi32 a b
theorem hi64 (a b : BitVec 64) : condHolds 8#4 (arithmetic true a b) = decide (b < a) :=
  FlagValue.hi64 a b
theorem ls32 (a b : BitVec 32) : condHolds 9#4 (arithmetic true a b) = decide (a ≤ b) := by
  rw [FlagValue.ls, FlagValue.hi32, notLt]
theorem ls64 (a b : BitVec 64) : condHolds 9#4 (arithmetic true a b) = decide (a ≤ b) := by
  rw [FlagValue.ls, FlagValue.hi64, notLt]

theorem natEq (a b : BitVec 64) : (a == b) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj]
theorem natNe (a b : BitVec 64) : (a != b) = !decide (a.toNat = b.toNat) := by
  rw [bne, natEq]
theorem natLe (a b : BitVec 64) : decide (a ≤ b) = decide (a.toNat ≤ b.toNat) := rfl
theorem natLt (a b : BitVec 64) : decide (a < b) = decide (a.toNat < b.toNat) := rfl

theorem zeroW (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) :
    cbzIsZero 0#1 r g = (BitVec.setWidth 32 g[r.toNat] == 0#32) := by
  rw [Loop.zero32 g r hr rfl]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj]
  rfl

theorem zeroX (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) :
    cbzIsZero 1#1 r g = (g[r.toNat] == 0#64) := by
  rw [Loop.zero64 g r hr rfl]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj]
  rfl

/-! ### Selects -/

theorem pickX (inc inv : Bool) (c fl : BitVec 4) (a b : BitVec 64) {p : Bool}
    (h : condHolds c fl = p) :
    FlagValue.choose true inc inv c fl a b = if p then a else Conditional.alter inc inv b := by
  subst h; rfl

theorem pickW (inc inv : Bool) (c fl : BitVec 4) (a b : BitVec 64) {p : Bool}
    (h : condHolds c fl = p) :
    FlagValue.choose false inc inv c fl a b =
      BitVec.setWidth 64 (if p then BitVec.setWidth 32 a
        else Conditional.alter inc inv (BitVec.setWidth 32 b)) := by
  subst h; rfl

end CertiFFI.Card.Entry.CallSafety.Exit
end
