/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepScalar
public import CertiFFI.Card.Walk.Counter
public import CertiFFI.Card.Walk.WordResult
public import CertiFFI.Card.Rules.Release.Export.KitL1Bits

/-! Scalar carry and select reductions over operand values and incoming NZCV. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.FlagValue
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

/-- NZCV is computed at the instruction width, before zero extension to Xd. -/
def arithmetic {w : Nat} (sub : Bool) (a b : BitVec w) : BitVec 4 :=
  (ArmFull.Functions.AddWithCarry a (AddSubImm.opnd2 sub b) (AddSubImm.cin sub)).2

def logical {w : Nat} (a : BitVec w) : BitVec 4 := LogicalImm.flags a

theorem eq32 (a b : BitVec 32) :
    condHolds 0#4 (arithmetic true a b) = (a == b) := by
  change (Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 2 2 == 1#1) = _
  rw [Counter.sub32]
  cases (a == b) <;> rfl

theorem eq64 (a b : BitVec 64) :
    condHolds 0#4 (arithmetic true a b) = (a == b) := by
  change (Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 2 2 == 1#1) = _
  rw [Counter.sub64]
  cases (a == b) <;> rfl

theorem ne (fl : BitVec 4) : condHolds 1#4 fl = !condHolds 0#4 fl := by rfl

private theorem carryBit (n z c v : BitVec 1) :
    condHolds 2#4 (n +++ z +++ c +++ v) = (c == 1#1) := by
  change ((n +++ z +++ c +++ v).extractLsb' 1 1 == 1#1) = _
  rw [BitVec.extractLsb'_append_eq_of_le (by decide), BitVec.extractLsb'_append_eq_right]

theorem hs64 (a b : BitVec 64) :
    condHolds 2#4 (arithmetic true a b) = decide (b.toNat ≤ a.toNat) := by
  rw [arithmetic, KitL1.sub64_flags, carryBit]
  cases decide (b.toNat ≤ a.toNat) <;> rfl

theorem hs32 (a b : BitVec 32) :
    condHolds 2#4 (arithmetic true a b) = decide (b.toNat ≤ a.toNat) := by
  change condHolds 2#4 (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 = _
  rw [KitL1.awc32_flags, carryBit]
  have diff : a + ~~~b + (1#1).setWidth 32 = a - b := by bv_omega
  rw [diff, BitVec.toNat_not]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  split <;> simp <;> omega

theorem hi (fl : BitVec 4) :
    condHolds 8#4 fl = (condHolds 2#4 fl && !condHolds 0#4 fl) := by
  revert fl
  decide +kernel


def operand (g : Vector (BitVec 64) 31) (r : BitVec 5) : BitVec 64 :=
  if h : r.toNat < 31 then g[r.toNat] else 0

private theorem readX (g : Vector (BitVec 64) 31) (r : BitVec 5) :
    KitL1.rd64G r g = operand g r := by
  unfold operand
  split
  · exact WordResult.read64 g r ‹_›
  · have := r.isLt
    simp [KitL1.rd64G, show r.toNat = 31 by omega]

private theorem readW (g : Vector (BitVec 64) 31) (r : BitVec 5) :
    KitL1.rd32G r g = WordResult.low (operand g r) := by
  unfold operand
  split
  · exact WordResult.read g r ‹_›
  · have := r.isLt
    simp only [KitL1.rd32G, show r.toNat = 31 by omega, ↓reduceIte]
    rfl

def carry (wide sub : Bool) (a b : BitVec 64) (fl : BitVec 4) : BitVec 64 × BitVec 4 :=
  let c := Sail.BitVec.extractLsb fl 1 1
  if wide then ArmFull.Functions.AddWithCarry a (AddSubImm.opnd2 sub b) c
  else
    let z := ArmFull.Functions.AddWithCarry (WordResult.low a)
      (AddSubImm.opnd2 sub (WordResult.low b)) c
    (Sail.BitVec.zeroExtend z.1 64, z.2)

theorem carry_eq (g : Vector (BitVec 64) 31) (sub : Bool) (x : AddSubCarry.Operands)
    (fl : BitVec 4) :
    carryVal sub x g (Sail.BitVec.extractLsb fl 1 1) =
      carry x.wide sub (operand g x.Rn) (operand g x.Rm) fl := by
  simp only [carryVal, carry, readX, readW]

def choose (wide inc inv : Bool) (cond fl : BitVec 4) (a b : BitVec 64) : BitVec 64 :=
  if wide then
    if condHolds cond fl then a else Conditional.alter inc inv b
  else Sail.BitVec.zeroExtend (if condHolds cond fl then WordResult.low a
    else Conditional.alter inc inv (WordResult.low b)) 64

theorem select_eq (g : Vector (BitVec 64) 31) (pc sp : BitVec 64)
    (inc inv : Bool) (x : Conditional.Operands) (fl : BitVec 4) :
    KitL1.selectU inc inv x (snapRegs pc g sp fl) =
      choose x.wide inc inv x.condition fl (operand g x.Rn) (operand g x.rhs) := by
  have regs : KitL1.gprVec (snapRegs pc g sp fl) = g := by
    ext i hi
    simp [KitL1.gprVec, snapRegs]
  have cond : KitL1.holdsU x.condition (snapRegs pc g sp fl) = condHolds x.condition fl := rfl
  rw [KitL1.selectU_val, regs, cond]
  simp only [choose, readX, readW]

theorem selectX (inc : Bool) (cond fl : BitVec 4) (a b : BitVec 64) :
    choose true inc false cond fl a b =
      if condHolds cond fl then a else if inc then b + 1 else b := by
  cases inc <;> rfl

theorem selectW (inc : Bool) (cond fl : BitVec 4) (a b : BitVec 64) :
    choose false inc false cond fl a b =
      BitVec.setWidth 64 (if condHolds cond fl then WordResult.low a
        else if inc then WordResult.low b + 1 else WordResult.low b) := by
  cases inc <;> rfl

theorem ls (fl : BitVec 4) : condHolds 9#4 fl = !condHolds 8#4 fl := by rfl

private theorem unsignedGT {w : Nat} (a b : BitVec w) :
    (decide (b.toNat ≤ a.toNat) && !(a == b)) = decide (b < a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
    BitVec.lt_def, Ne, ← BitVec.toNat_inj]
  omega

theorem hi32 (a b : BitVec 32) :
    condHolds 8#4 (arithmetic true a b) = decide (b < a) := by
  rw [hi, hs32, eq32, unsignedGT]

theorem hi64 (a b : BitVec 64) :
    condHolds 8#4 (arithmetic true a b) = decide (b < a) := by
  rw [hi, hs64, eq64, unsignedGT]

/-- CSINC uses the inverse condition for CINC and CSET. -/
theorem increment (cond fl : BitVec 4) (x : BitVec 64) :
    choose true true false cond fl x x = if !condHolds cond fl then x + 1 else x := by
  rw [selectX]
  cases condHolds cond fl <;> rfl

theorem setBit (wide : Bool) (cond fl : BitVec 4) :
    choose wide true false cond fl 0#64 0#64 = if !condHolds cond fl then 1#64 else 0#64 := by
  cases wide
  · rw [selectW]
    cases condHolds cond fl <;> rfl
  · rw [selectX]
    cases condHolds cond fl <;> rfl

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

theorem logicalZero {w : Nat} (a : BitVec w) :
    condHolds 0#4 (logical a) = (a == 0) := by
  -- Expose Z directly so no equation lemma for the flag packer is generated.
  let n := BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access a (Sail.Int.toNatChecked (↑w - 1))])
  change (((n +++ (if ArmFull.Functions.IsZero a then 1#1 else 0#1)) +++ 0#2).extractLsb' 2 1 == 1#1) = _
  rw [BitVec.extractLsb'_append_eq_of_le (by decide), BitVec.extractLsb'_append_eq_right]
  have z : ArmFull.Functions.IsZero a = (a == 0) := by
    unfold ArmFull.Functions.IsZero
    apply congrArg (fun b => a == b)
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.castWidth, Sail.BitVec.length]
  rw [z]
  cases (a == 0) <;> rfl

end CertiFFI.Card.Entry.CallSafety.FlagValue
end
