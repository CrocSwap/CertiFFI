/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopScalar

/-! Signed arithmetic for 32-bit results. The inputs may have arbitrary high bits.
The two clamp lemmas cover a narrow sum with overflow and a sign-extended sum. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SignedValue
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open FlagValue
set_option autoImplicit false

theorem overflow32 (a b : BitVec 32) :
    condHolds 6#4 (arithmetic false a b) = a.saddOverflow b := by
  change condHolds 6#4 (ArmFull.Functions.AddWithCarry a b 0#1).2 = _
  rw [KitL1.awc32_flags]
  have bit (n z c v : BitVec 1) : condHolds 6#4 (n +++ z +++ c +++ v) = (v == 1#1) := by
    revert n z c v
    decide +kernel
  rw [bit]
  have ha := (a+b).le_toInt
  have hb := BitVec.toInt_lt (x := a+b)
  by_cases h : a.saddOverflow b
  · have hn : (a+b).toInt ≠ a.toInt + b.toInt := by
      simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    simp [h]; simpa only [BitVec.toInt_add] using hn
  · simp [BitVec.toInt_add_of_not_saddOverflow h, h]

theorem ge64 (a b : BitVec 64) :
    condHolds 10#4 (arithmetic true a b) = decide (b.toInt ≤ a.toInt) := by
  rw [arithmetic, KitL1.sub64_flags]
  have bits (n z c v : Bool) :
      condHolds 10#4 (BitVec.ofBool n +++ BitVec.ofBool z +++ BitVec.ofBool c +++ BitVec.ofBool v) =
        (n == v) := by revert n z c v; decide +kernel
  rw [bits, Bool.eq_iff_iff]
  have ha := a.le_toInt
  have hb := b.le_toInt
  have hA := BitVec.toInt_lt (x := a)
  have hB := BitVec.toInt_lt (x := b)
  have hr := BitVec.toInt_sub (x := a) (y := b)
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide] at hr
  rw [BitVec.toInt_eq_msb_cond (a-b), BitVec.msb_eq_decide]
  rw [beq_iff_eq, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  simp only [Int.bmod, decide_eq_true_eq] at hr
  split at hr <;> split at hr <;> split <;> omega

theorem extend (v : BitVec 64) :
    AddSubExtend.regValue (AddSubExtend.kind 6) 0 v = (v.setWidth 32).signExtend 64 := by
  change BitVec.signExtend 64 (v.extractLsb' 0 32 +++ (0#0)) = _
  rw [BitVec.append_zero_width, BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64)]

theorem gt64 (a b : BitVec 64) :
    condHolds 12#4 (arithmetic true a b) = decide (b.toInt < a.toInt) := by
  have gt (fl : BitVec 4) : condHolds 12#4 fl = (condHolds 10#4 fl && !condHolds 0#4 fl) := by
    revert fl; decide +kernel
  rw [gt, ge64, eq64, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
  simp only [Ne, ← BitVec.toInt_inj]
  omega

theorem signedLow (v : BitVec 64) :
    ((if v.getLsbD 31 then ~~~4294967295#64 else 0#64) |||
      ((v.rotateRight 0) &&& 4294967295#64)) = (v.setWidth 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last]
  have m : (4294967295#64).getLsbD i = decide (i < 32) := by
    change ((4294967295 : Nat).testBit i) = _
    rw [show (4294967295 : Nat) = 2^32-1 by decide, Nat.testBit_two_pow_sub_one]
  rw [m]
  cases h : v.getLsbD 31 <;> by_cases lt : i < 32 <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, m, lt, decide_true, decide_false,
      show 32 - 1 = 31 by rfl] <;> simp [hi]

theorem lt64 (a b : BitVec 64) :
    condHolds 11#4 (arithmetic true a b) = true ↔ ¬ b.toInt ≤ a.toInt := by
  change (!condHolds 10#4 (arithmetic true a b)) = true ↔ _
  rw [ge64]
  simp

theorem lowChoose (c fl : BitVec 4) (a b : BitVec 64) :
    (choose false false false c fl a b).setWidth 32 =
      if condHolds c fl then a.setWidth 32 else b.setWidth 32 := by
  change ((if condHolds c fl then a.setWidth 32 else b.setWidth 32).setWidth 64).setWidth 32 = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem wideClamp (a b : BitVec 32) :
    let z := b.signExtend 64 + a.signExtend 64
    (if 2147483647 < z.toInt then 2147483647#32
     else if -2147483648 ≤ z.toInt then z.setWidth 32 else 2147483648#32) =
      BitVec.ofInt 32 (max (-2147483648) (min 2147483647 (a.toInt+b.toInt))) := by
  intro z
  have la := a.le_toInt
  have lb := b.le_toInt
  have ha := BitVec.toInt_lt (x := a)
  have hb := BitVec.toInt_lt (x := b)
  have hz : z.toInt = a.toInt + b.toInt := by
    unfold z
    rw [BitVec.toInt_add,
      BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
      BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64), Int.bmod_eq_of_le] <;> omega
  rw [hz]
  split
  · rw [show max (-2147483648) (min 2147483647 (a.toInt+b.toInt)) = 2147483647 by omega]
    rfl
  split
  · rw [show max (-2147483648) (min 2147483647 (a.toInt+b.toInt)) = a.toInt+b.toInt by omega, ← hz]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toInt_eq_msb_cond]
    split <;> omega
  · rw [show max (-2147483648) (min 2147483647 (a.toInt+b.toInt)) = -2147483648 by omega]
    rfl

theorem overflowClamp (a b : BitVec 32) :
    (if a.saddOverflow b then
       if (a+b).msb then 2147483647#32 else 2147483648#32
     else a+b) = BitVec.ofInt 32 (max (-2147483648) (min 2147483647 (a.toInt+b.toInt))) := by
  have la := a.le_toInt
  have lb := b.le_toInt
  have ha := BitVec.toInt_lt (x := a)
  have hb := BitVec.toInt_lt (x := b)
  have sum : a+b = BitVec.ofInt 32 (a.toInt+b.toInt) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, sum,
    BitVec.msb_eq_decide, BitVec.toNat_ofInt]
  split
  · split
    · rw [show max (-2147483648) (min 2147483647 (a.toInt + b.toInt)) = 2147483647 by omega]
      rfl
    · rw [show max (-2147483648) (min 2147483647 (a.toInt + b.toInt)) = -2147483648 by omega]
      rfl
  · congr 1
    omega

theorem signMask (s : BitVec 32) :
    (((if s.getLsbD 31 then ~~~1#32 else 0#32) ||| ((s.rotateRight 31) &&& 1#32)) ^^^ 2147483648#32) =
    (if s.msb then 2147483647#32 else 2147483648#32) := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_rotateRight_of_lt (by decide),
      BitVec.msb_eq_getLsbD_last]
  simp only [show 0 < 32 - 31 by decide, ↓reduceIte, Nat.add_zero, show 32-1 = 31 by rfl]
  cases s.getLsbD 31 <;> rfl

theorem narrow (v : BitVec 64) : v.extractLsb' 0 32 = v.setWidth 32 :=
  (BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64)).symm

end CertiFFI.Card.Entry.CallSafety.SignedValue
end
