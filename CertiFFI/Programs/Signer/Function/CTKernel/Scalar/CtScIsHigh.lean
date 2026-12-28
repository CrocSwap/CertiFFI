/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsHigh
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsHighWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Common
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Checks
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
public import CertiFFI.Card.Walk.Immediate
public import CertiFFI.Card.Walk.Movk
public import CertiFFI.Card.Walk.MovnAdr
public import CertiFFI.Card.Walk.Adds
public import CertiFFI.Card.Walk.Shift
public import CertiFFI.Card.Walk.AddSubCarry
public import CertiFFI.Card.Walk.BitfieldMore
public import CertiFFI.Card.Walk.Ubfm
public import CertiFFI.Card.Walk.Csel
public import CertiFFI.Card.Walk.CselMore

open IsaWitness.Release.Export.KitL1 (bitfieldG gprVec moveWideG selectU)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScIsHigh

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsHigh
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsHighWalk
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Checks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.Forms.Conditional IsaWitness.Forms.Impl.Forms.LogicalShift
open Sail ArmFull

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-! ## Pure borrow-propagation algebra for `ct_sc_is_high` -/

private def highFlag (b : Bool) : BitVec 64 := if b then -1#64 else 0#64

private theorem borrowPropStep (d H : BitVec 64) (b : Bool) :
    let x8 := highFlag b
    let diff := x8 - d
    let ca := subCarry64 x8 d
    let x8' := if ca = 1#1 then x8 else x8 - 1#64
    let cb := addCarry64 diff H
    let x8'' := if cb = 1#1 then x8' + 1#64 else x8'
    x8'' = highFlag (decide (d.toNat + (if b then 1 else 0) > H.toNat)) := by
  have hd := d.isLt; have hHv := H.isLt
  cases b
  · simp only [highFlag, Bool.false_eq_true, ↓reduceIte, subCarry64, addCarry64]
    by_cases hd0 : d.toNat = 0
    · have hdeq : d = 0#64 := BitVec.eq_of_toNat_eq hd0
      subst hdeq
      have hca : (if (0#64 : BitVec 64).toNat ≤ (0#64 : BitVec 64).toNat then 1#1 else 0#1) = 1#1 := by decide
      have hdiff : (0#64 : BitVec 64) - 0#64 = 0#64 := by decide
      have hcb : (if (0#64 : BitVec 64).toNat + H.toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
        simp only [BitVec.toNat_ofNat]; rw [ite_eq_right (by omega)]
      rw [hca, hdiff, hcb]
      simp only [↓reduceIte, show (0#1 = 1#1) = False by decide]
      have hgt : ¬ ((0#64 : BitVec 64).toNat + 0 > H.toNat) := by simp only [BitVec.toNat_ofNat]; omega
      rw [decide_eq_false hgt]; rfl
    · have hca : (if d.toNat ≤ (0#64 : BitVec 64).toNat then 1#1 else 0#1) = 0#1 := by
        simp only [BitVec.toNat_ofNat]; rw [ite_eq_right (by omega)]
      have hdiff : (0#64 - d).toNat = 2^64 - d.toNat := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      rw [hca]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
      have hm1 : (0#64 : BitVec 64) - 1#64 = -1#64 := by decide
      rw [hm1]
      by_cases hgt : d.toNat > H.toNat
      · have hcb : (if (0#64 - d).toNat + H.toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
          rw [hdiff]; rw [ite_eq_right (by omega)]
        rw [hcb]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
        have hgt0 : d.toNat + 0 > H.toNat := by omega
        rw [decide_eq_true hgt0]; rfl
      · have hcb : (if (0#64 - d).toNat + H.toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
          rw [hdiff]; rw [ite_eq_left (by omega)]
        rw [hcb]; simp only [↓reduceIte, show (-1#64 : BitVec 64) + 1#64 = 0#64 by decide]
        have hgt0 : ¬ (d.toNat + 0 > H.toNat) := by omega
        rw [decide_eq_false hgt0]; rfl
  · simp only [highFlag, ↓reduceIte, subCarry64, addCarry64]
    have hm1 : (-1#64 : BitVec 64).toNat = 2^64 - 1 := by decide
    have hca : (if d.toNat ≤ (-1#64 : BitVec 64).toNat then 1#1 else 0#1) = 1#1 := by
      rw [hm1]; rw [ite_eq_left (by omega)]
    have hdiff : (-1#64 - d).toNat = 2^64 - 1 - d.toNat := by
      rw [BitVec.toNat_sub, hm1]; omega
    rw [hca]; simp only [↓reduceIte]
    by_cases hgt : d.toNat + 1 > H.toNat
    · have hcb : (if (-1#64 - d).toNat + H.toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
        rw [hdiff]; rw [ite_eq_right (by omega)]
      rw [hcb]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
      rw [decide_eq_true hgt]; rfl
    · have hcb : (if (-1#64 - d).toNat + H.toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
        rw [hdiff]; rw [ite_eq_left (by omega)]
      rw [hcb]; simp only [↓reduceIte, show (-1#64 : BitVec 64) + 1#64 = 0#64 by decide]
      rw [decide_eq_false hgt]; rfl

private theorem borrowPropStepMax (d : BitVec 64) (b : Bool) :
    let x8 := highFlag b
    let cb := addCarry64 x8 (~~~d)
    let x8' := if cb = 1#1 then x8 + 1#64 else x8
    x8' = highFlag (decide (d.toNat + (if b then 1 else 0) > scH2.toNat)) := by
  have hd := d.isLt
  have hH2 : scH2.toNat = 2^64 - 1 := by decide
  have hnot : (~~~d).toNat = 2^64 - 1 - d.toNat := BitVec.toNat_not
  cases b
  · simp only [highFlag, Bool.false_eq_true, ↓reduceIte, addCarry64]
    have hcb : (if (0#64 : BitVec 64).toNat + (~~~d).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
      rw [hnot]; simp only [BitVec.toNat_ofNat]; rw [ite_eq_right (by omega)]
    rw [hcb]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
    have hgt : ¬ (d.toNat + 0 > scH2.toNat) := by rw [hH2]; omega
    rw [decide_eq_false hgt]; rfl
  · simp only [highFlag, ↓reduceIte, addCarry64]
    have hm1 : (-1#64 : BitVec 64).toNat = 2^64 - 1 := by decide
    by_cases hgt : d.toNat + 1 > scH2.toNat
    · have hcb : (if (-1#64 : BitVec 64).toNat + (~~~d).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
        rw [hm1, hnot]; rw [ite_eq_right (by rw [hH2] at hgt; omega)]
      rw [hcb]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
      rw [decide_eq_true hgt]; rfl
    · have hcb : (if (-1#64 : BitVec 64).toNat + (~~~d).toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
        rw [hm1, hnot]; rw [ite_eq_left (by rw [hH2] at hgt; omega)]
      rw [hcb]; simp only [↓reduceIte, show (-1#64 : BitVec 64) + 1#64 = 0#64 by decide]
      rw [decide_eq_false hgt]; rfl

private def h0 (a : Limbs4) : Bool := decide (a.d0.toNat > scH0.toNat)
private def h1 (a : Limbs4) : Bool := decide (a.d1.toNat + (if h0 a then 1 else 0) > scH1.toNat)
private def h2 (a : Limbs4) : Bool := decide (a.d2.toNat + (if h1 a then 1 else 0) > scH2.toNat)
private def h3 (a : Limbs4) : Bool := decide (a.d3.toNat + (if h2 a then 1 else 0) > scH3.toNat)

private theorem h3_eq_is_high (a : Limbs4) :
    h3 a = decide (a.val > scH) := by
  have hd0 := a.d0.isLt; have hd1 := a.d1.isLt; have hd2 := a.d2.isLt; have hd3 := a.d3.isLt
  have hH0 : scH0.toNat = 0xDFE92F46681B20A0 := by decide
  have hH1 : scH1.toNat = 0x5D576E7357A4501D := by decide
  have hH2 : scH2.toNat = 0xFFFFFFFFFFFFFFFF := by decide
  have hH3 : scH3.toNat = 0x7FFFFFFFFFFFFFFF := by decide
  have hH : scH = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0 := by decide
  unfold h3 h2 h1 h0 Limbs4.val
  rw [hH0, hH1, hH2, hH3, hH]
  by_cases c0 : a.d0.toNat > 0xDFE92F46681B20A0
  · simp only [c0, decide_true, ↓reduceIte]
    by_cases c1 : a.d1.toNat + 1 > 0x5D576E7357A4501D
    · simp only [c1, decide_true, ↓reduceIte]
      by_cases c2 : a.d2.toNat + 1 > 0xFFFFFFFFFFFFFFFF
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : a.d3.toNat + 1 > 0x7FFFFFFFFFFFFFFF <;> simp <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases c3 : a.d3.toNat + 0 > 0x7FFFFFFFFFFFFFFF <;> simp <;> omega
    · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have c2 : ¬ (a.d2.toNat + 0 > 0xFFFFFFFFFFFFFFFF) := by omega
      simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c3 : a.d3.toNat + 0 > 0x7FFFFFFFFFFFFFFF <;> simp <;> omega
  · simp only [c0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : a.d1.toNat + 0 > 0x5D576E7357A4501D
    · simp only [c1, decide_true, ↓reduceIte]
      by_cases c2 : a.d2.toNat + 1 > 0xFFFFFFFFFFFFFFFF
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : a.d3.toNat + 1 > 0x7FFFFFFFFFFFFFFF <;> simp <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases c3 : a.d3.toNat + 0 > 0x7FFFFFFFFFFFFFFF <;> simp <;> omega
    · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have c2 : ¬ (a.d2.toNat + 0 > 0xFFFFFFFFFFFFFFFF) := by omega
      simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c3 : a.d3.toNat + 0 > 0x7FFFFFFFFFFFFFFF <;> simp <;> omega

private theorem sbfm63_highFlag (s : State) (rn rd : BitVec 5) (ln : rn.toNat < 31)
    (hm : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).isSome = true)
    (b : Bool) (hs : s.regs.gpr[rn.toNat]'ln = highFlag b) :
    bitfieldG true true ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).1
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).2
      (gprVec (projRegs s)) = highFlag b := by
  obtain ⟨hwm, htm⟩ := masks_63_63 rn rd hm
  rw [bitfield64_inzero_eq s true 63#6 63#6 rn rd ln hm (highFlag b) (-1#64) 1#64 hs hwm htm]
  cases b <;> (apply BitVec.eq_of_toNat_eq; decide +kernel)

private theorem ubfm63_highFlag (s : State) (rn rd : BitVec 5) (ln : rn.toNat < 31)
    (hm : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).isSome = true)
    (b : Bool) (hs : s.regs.gpr[rn.toNat]'ln = highFlag b) :
    bitfieldG false true ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).1
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).2
      (gprVec (projRegs s)) = if b then 1#64 else 0#64 := by
  obtain ⟨hwm, htm⟩ := masks_63_63 rn rd hm
  rw [bitfield64_inzero_eq s false 63#6 63#6 rn rd ln hm (highFlag b) (-1#64) 1#64 hs hwm htm]
  cases b <;> (apply BitVec.eq_of_toNat_eq; decide +kernel)

/-! ## Cached `Continues` and field literals for steps 0..26 -/

private theorem cont0  : Continues (words 0)  := rcMovz.cont (by decide +kernel) (by decide +kernel)
private theorem cont1  : Continues (words 1)  := continues_mem_of_decide (words 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont2  : Continues (words 2)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont3  : Continues (words 3)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont4  : Continues (words 4)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont5  : Continues (words 5)  := rcSubsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont6  : Continues (words 6)  := rcCsinv.cont (by decide +kernel) (by decide +kernel)
private theorem cont7  : Continues (words 7)  := rcSubsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont8  : Continues (words 8)  := rcMovz.cont (by decide +kernel) (by decide +kernel)
private theorem cont9  : Continues (words 9)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont10 : Continues (words 10) := rcSbc.cont (by decide +kernel) (by decide +kernel)
private theorem cont11 : Continues (words 11) := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont12 : Continues (words 12) := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont13 : Continues (words 13) := rcAddsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont14 : Continues (words 14) := continues_mem_of_decide (words 14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont15 : Continues (words 15) := rcCsinc.cont (by decide +kernel) (by decide +kernel)
private theorem cont16 : Continues (words 16) := rcSbfm.cont (by decide +kernel) (by decide +kernel)
private theorem cont17 : Continues (words 17) := rcOrn.cont (by decide +kernel) (by decide +kernel)
private theorem cont18 : Continues (words 18) := rcAddsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont19 : Continues (words 19) := rcCsinc.cont (by decide +kernel) (by decide +kernel)
private theorem cont20 : Continues (words 20) := rcSbfm.cont (by decide +kernel) (by decide +kernel)
private theorem cont21 : Continues (words 21) := rcSubsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont22 : Continues (words 22) := rcMovn.cont (by decide +kernel) (by decide +kernel)
private theorem cont23 : Continues (words 23) := rcSbc.cont (by decide +kernel) (by decide +kernel)
private theorem cont24 : Continues (words 24) := rcAddsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont25 : Continues (words 25) := rcCsinc.cont (by decide +kernel) (by decide +kernel)
private theorem cont26 : Continues (words 26) := rcUbfm.cont (by decide +kernel) (by decide +kernel)

private def f0  : MoveWide.Fields        := ⟨1#1, 0#2, 8352#16, 9#5⟩
private def f1  : LdpOffset.Fields       := ⟨1#1, 0#7, 10#5, 0#5, 8#5⟩
private def f2  : MoveWide.Fields        := ⟨1#1, 1#2, 26651#16, 9#5⟩
private def f3  : MoveWide.Fields        := ⟨1#1, 2#2, 12102#16, 9#5⟩
private def f4  : MoveWide.Fields        := ⟨1#1, 3#2, 57321#16, 9#5⟩
private def f5  : AddSubShift.Fields     := ⟨1#1, 0#2, 9#5, 0#6, 8#5, 31#5⟩
private def f6  : Csinv.Fields           := ⟨1#1, 31#5, 9#4, 31#5, 8#5⟩
private def f7  : AddSubShift.Fields     := ⟨1#1, 0#2, 10#5, 0#6, 8#5, 9#5⟩
private def f8  : MoveWide.Fields        := ⟨1#1, 0#2, 20509#16, 10#5⟩
private def f9  : MoveWide.Fields        := ⟨1#1, 1#2, 22436#16, 10#5⟩
private def f10 : AddSubCarry.Sbc.Fields := ⟨1#1, 31#5, 8#5, 8#5⟩
private def f11 : MoveWide.Fields        := ⟨1#1, 2#2, 28275#16, 10#5⟩
private def f12 : MoveWide.Fields        := ⟨1#1, 3#2, 23895#16, 10#5⟩
private def f13 : AddSubShift.Fields     := ⟨1#1, 0#2, 10#5, 0#6, 9#5, 31#5⟩
private def f14 : LdpOffset.Fields       := ⟨1#1, 2#7, 10#5, 0#5, 9#5⟩
private def f15 : Csinc.Fields           := ⟨1#1, 8#5, 3#4, 8#5, 8#5⟩
private def f16 : MaskImmediate.Fields   := ⟨1#1, 1#1, 63#6, 63#6, 8#5, 8#5⟩
private def f17 : Orn.Fields             := ⟨1#1, 0#2, 9#5, 0#6, 31#5, 9#5⟩
private def f18 : AddSubShift.Fields     := ⟨1#1, 0#2, 9#5, 0#6, 8#5, 31#5⟩
private def f19 : Csinc.Fields           := ⟨1#1, 8#5, 3#4, 8#5, 8#5⟩
private def f20 : MaskImmediate.Fields   := ⟨1#1, 1#1, 63#6, 63#6, 8#5, 8#5⟩
private def f21 : AddSubShift.Fields     := ⟨1#1, 0#2, 10#5, 0#6, 8#5, 9#5⟩
private def f22 : MoveWide.Fields        := ⟨1#1, 3#2, 32768#16, 10#5⟩
private def f23 : AddSubCarry.Sbc.Fields := ⟨1#1, 31#5, 8#5, 8#5⟩
private def f24 : AddSubShift.Fields     := ⟨1#1, 0#2, 10#5, 0#6, 9#5, 31#5⟩
private def f25 : Csinc.Fields           := ⟨1#1, 8#5, 3#4, 8#5, 8#5⟩
private def f26 : MaskImmediate.Fields   := ⟨1#1, 1#1, 63#6, 63#6, 8#5, 0#5⟩

/-! ## Step invariant -/

private def StepInv (g₀ : Vector (BitVec 64) 31) (sp₀ aPtr : BitVec 64) (a : Limbs4) : Nat → State → Prop
  | 0,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ FramePreserved g₀ sp₀ s
  | 1,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[9] = 0x00000000000020A0#64 ∧ FramePreserved g₀ sp₀ s
  | 2,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x00000000000020A0#64 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 3,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x00000000681B20A0#64 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 4,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x00002F46681B20A0#64 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 5,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = scH0 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 6,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.PSTATE.C = subCarry64 a.d0 scH0 ∧ s.regs.PSTATE.Z = (if a.d0 = scH0 then 1#1 else 0#1) ∧ FramePreserved g₀ sp₀ s
  | 7,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = highFlag (h0 a) ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 8,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = highFlag (h0 a) ∧ s.regs.gpr[9] = highFlag (h0 a) - a.d1 ∧ s.regs.PSTATE.C = subCarry64 (highFlag (h0 a)) a.d1 ∧ FramePreserved g₀ sp₀ s
  | 9,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = highFlag (h0 a) ∧ s.regs.gpr[9] = highFlag (h0 a) - a.d1 ∧ s.regs.gpr[10] = 0x000000000000501D#64 ∧ s.regs.PSTATE.C = subCarry64 (highFlag (h0 a)) a.d1 ∧ FramePreserved g₀ sp₀ s
  | 10, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = highFlag (h0 a) ∧ s.regs.gpr[9] = highFlag (h0 a) - a.d1 ∧ s.regs.gpr[10] = 0x0000000057A4501D#64 ∧ s.regs.PSTATE.C = subCarry64 (highFlag (h0 a)) a.d1 ∧ FramePreserved g₀ sp₀ s
  | 11, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = (if subCarry64 (highFlag (h0 a)) a.d1 = 1#1 then highFlag (h0 a) else highFlag (h0 a) - 1#64) ∧ s.regs.gpr[9] = highFlag (h0 a) - a.d1 ∧ s.regs.gpr[10] = 0x0000000057A4501D#64 ∧ FramePreserved g₀ sp₀ s
  | 12, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = (if subCarry64 (highFlag (h0 a)) a.d1 = 1#1 then highFlag (h0 a) else highFlag (h0 a) - 1#64) ∧ s.regs.gpr[9] = highFlag (h0 a) - a.d1 ∧ s.regs.gpr[10] = 0x00006E7357A4501D#64 ∧ FramePreserved g₀ sp₀ s
  | 13, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = (if subCarry64 (highFlag (h0 a)) a.d1 = 1#1 then highFlag (h0 a) else highFlag (h0 a) - 1#64) ∧ s.regs.gpr[9] = highFlag (h0 a) - a.d1 ∧ s.regs.gpr[10] = scH1 ∧ FramePreserved g₀ sp₀ s
  | 14, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = (if subCarry64 (highFlag (h0 a)) a.d1 = 1#1 then highFlag (h0 a) else highFlag (h0 a) - 1#64) ∧ s.regs.PSTATE.C = addCarry64 (highFlag (h0 a) - a.d1) scH1 ∧ FramePreserved g₀ sp₀ s
  | 15, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = (if subCarry64 (highFlag (h0 a)) a.d1 = 1#1 then highFlag (h0 a) else highFlag (h0 a) - 1#64) ∧ s.regs.gpr[9] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧ s.regs.PSTATE.C = addCarry64 (highFlag (h0 a) - a.d1) scH1 ∧ FramePreserved g₀ sp₀ s
  | 16, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = highFlag (h1 a) ∧ s.regs.gpr[9] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 17, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = highFlag (h1 a) ∧ s.regs.gpr[9] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 18, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = highFlag (h1 a) ∧ s.regs.gpr[9] = ~~~a.d2 ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 19, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = highFlag (h1 a) ∧ s.regs.gpr[10] = a.d3 ∧ s.regs.PSTATE.C = addCarry64 (highFlag (h1 a)) (~~~a.d2) ∧ FramePreserved g₀ sp₀ s
  | 20, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = highFlag (h2 a) ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 21, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = highFlag (h2 a) ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 22, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = highFlag (h2 a) ∧ s.regs.gpr[9] = highFlag (h2 a) - a.d3 ∧ s.regs.PSTATE.C = subCarry64 (highFlag (h2 a)) a.d3 ∧ FramePreserved g₀ sp₀ s
  | 23, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = highFlag (h2 a) ∧ s.regs.gpr[9] = highFlag (h2 a) - a.d3 ∧ s.regs.gpr[10] = scH3 ∧ s.regs.PSTATE.C = subCarry64 (highFlag (h2 a)) a.d3 ∧ FramePreserved g₀ sp₀ s
  | 24, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = (if subCarry64 (highFlag (h2 a)) a.d3 = 1#1 then highFlag (h2 a) else highFlag (h2 a) - 1#64) ∧ s.regs.gpr[9] = highFlag (h2 a) - a.d3 ∧ s.regs.gpr[10] = scH3 ∧ FramePreserved g₀ sp₀ s
  | 25, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = (if subCarry64 (highFlag (h2 a)) a.d3 = 1#1 then highFlag (h2 a) else highFlag (h2 a) - 1#64) ∧ s.regs.PSTATE.C = addCarry64 (highFlag (h2 a) - a.d3) scH3 ∧ FramePreserved g₀ sp₀ s
  | 26, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = highFlag (h3 a) ∧ FramePreserved g₀ sp₀ s
  | _,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = (if a.val > scH then 1#64 else 0#64) ∧ FramePreserved g₀ sp₀ s

/-! ## Main joined contract for `ct_sc_is_high` -/

theorem ct_sc_is_high_contract (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (aPtr : BitVec 64) (a : Limbs4) (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ FramePreserved g₀ sp₀ s)
      (fun s => HasLimbs4 s aPtr a ∧
        s.regs.gpr[0] = (if a.val > scH then 1#64 else 0#64) ∧
        FramePreserved g₀ sp₀ s) := by
  refine walk_run E base (StepInv g₀ sp₀ aPtr a) ?_
  intro i hi
  have hmem : E.code (pcAt base i) (words i) := hcode i (Nat.lt_of_succ_lt hi)
  have hnext : E.code (pcAt base (i + 1)) (words (i + 1)) := hcode (i + 1) hi
  match i with
  | 0 =>
    intro s hAt ⟨hL, hx0, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movz cur.ready (regGuardOfCursor cur (by decide +kernel) cont0)
      f0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont0 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 0)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_Z f0 (gprVec (projRegs s)) = 0x00000000000020A0#64 := by
      rw [f0, movz64_eq]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 1 =>
    intro s hAt ⟨hL, hx0, hx9, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f1.Rn s.regs + LdpOffset.offset f1 = aPtr := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f1 = 0#64 by decide]; simp [f1, hx0]
    have hg : PairGuard s (words 1) f1 a.d0 a.d1 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
       by decide, by decide, by decide +kernel, avoids_of_continues cont1,
       cur.bt, by intro h; simp [f1] at h, hbase ▸ hL.1⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont1 res (by rw [res.pc, hpc]; exact pcAt_step base entry 1)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 8 a.d0).setIfInBounds 10 a.d1 := res.gpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' res.frame,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))⟩
  | 2 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont2)
      f2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont2 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 2)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f2 (gprVec (projRegs s)) = 0x00000000681B20A0#64 := by
      rw [f2, movk64_eq s 1#2 26651#16 9#5 (by decide) _ hx9]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 3 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont3)
      f3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont3 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 3)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f3 (gprVec (projRegs s)) = 0x00002F46681B20A0#64 := by
      rw [f3, movk64_eq s 2#2 12102#16 9#5 (by decide) _ hx9]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 4 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont4)
      f4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont4 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 4)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f4 (gprVec (projRegs s)) = scH0 := by
      rw [f4, movk64_eq s 3#2 57321#16 9#5 (by decide) _ hx9]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 5 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := subsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont5)
      f5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont5 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 5)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := subsShift64_val_cz s 8#5 9#5 31#5 (by decide) (by decide)
    have hC : t.regs.PSTATE.C = subCarry64 a.d0 scH0 := by
      rw [res.out.2.2.1.2.2.1, f5, hfl.2.1]; simp only [BitVec.toNat_ofNat]; rw [hx8, hx9]
    have hZ : t.regs.PSTATE.Z = (if a.d0 = scH0 then 1#1 else 0#1) := by
      rw [res.out.2.2.1.2.1, f5, hfl.2.2]; simp only [BitVec.toNat_ofNat]; rw [hx8, hx9]
    have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hg, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hg, gpr_set_ne (by decide) (by decide), hx10],
      hC, hZ, framePreserved_set hFr res.out.2.2.2.1 hg (Or.inr rfl)⟩
  | 6 =>
    intro s hAt ⟨hL, hx0, hx10, hC, hZ, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csinv cur.ready (regGuardOfCursor cur (by decide +kernel) cont6)
      f6 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont6 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 6)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : selectU false true (Csinv.operands f6) (projRegs s) = highFlag (h0 a) := by
      rw [f6, csinv_ls_xzr_val s cur.ready.el 8#5, hC, hZ]
      unfold subCarry64 h0 highFlag
      by_cases hgt : a.d0.toNat > scH0.toNat
      · have hle : scH0.toNat ≤ a.d0.toNat := by omega
        have hne : a.d0 ≠ scH0 := fun heq => by rw [heq] at hgt; omega
        simp [hgt, hle, hne]
      · by_cases heq : a.d0 = scH0
        · simp [heq]
        · have hlt : ¬ (scH0.toNat ≤ a.d0.toNat) := by
            intro hle; exact heq (BitVec.eq_of_toNat_eq (by omega))
          simp [hgt, hlt]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 7 =>
    intro s hAt ⟨hL, hx0, hx8, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := subsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont7)
      f7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont7 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 7)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := subsShift64_val_cz s 8#5 10#5 9#5 (by decide) (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1
    rw [f7, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx8, hx10] at hgpr
    have hC : t.regs.PSTATE.C = subCarry64 (highFlag (h0 a)) a.d1 := by
      rw [res.out.2.2.1.2.2.1, f7, hfl.2.1]; simp only [BitVec.toNat_ofNat]; rw [hx8, hx10]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 8 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movz cur.ready (regGuardOfCursor cur (by decide +kernel) cont8)
      f8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont8 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 8)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_Z f8 (gprVec (projRegs s)) = 0x000000000000501D#64 := by
      rw [f8, movz64_eq]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [res.out.2.2.1.2.2.1, userNZCV_C s cur.ready.el]; exact hC,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 9 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont9)
      f9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont9 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 9)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f9 (gprVec (projRegs s)) = 0x0000000057A4501D#64 := by
      rw [f9, movk64_eq s 1#2 22436#16 10#5 (by decide) _ hx10]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [res.out.2.2.1.2.2.1, userNZCV_C s cur.ready.el]; exact hC,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 10 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := sbc cur.ready (regGuardOfCursor cur (by decide +kernel) cont10)
      f10 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont10 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 10)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (carryResult true (AddSubCarry.Sbc.operands f10) (projRegs s)).1 =
        (if subCarry64 (highFlag (h0 a)) a.d1 = 1#1 then highFlag (h0 a) else highFlag (h0 a) - 1#64) := by
      rw [f10, sbc64_xn_xzr s cur.ready.el 8#5 8#5 (by decide), hC]; simp only [BitVec.toNat_ofNat]; rw [hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 11 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont11)
      f11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont11 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 11)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f11 (gprVec (projRegs s)) = 0x00006E7357A4501D#64 := by
      rw [f11, movk64_eq s 2#2 28275#16 10#5 (by decide) _ hx10]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 12 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont12)
      f12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont12 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 12)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f12 (gprVec (projRegs s)) = scH1 := by
      rw [f12, movk64_eq s 3#2 23895#16 10#5 (by decide) _ hx10]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 13 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont13)
      f13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont13 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 13)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := addsShift64_val_c s 9#5 10#5 31#5 (by decide) (by decide)
    have hC : t.regs.PSTATE.C = addCarry64 (highFlag (h0 a) - a.d1) scH1 := by
      rw [res.out.2.2.1.2.2.1, f13, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx9, hx10]
    have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hg, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hg, gpr_set_ne (by decide) (by decide), hx8],
      hC, framePreserved_set hFr res.out.2.2.2.1 hg (Or.inr rfl)⟩
  | 14 =>
    intro s hAt ⟨hL, hx0, hx8, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f14.Rn s.regs + LdpOffset.offset f14 = aPtr + 16#64 := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f14 = 16#64 by decide]; simp [f14, hx0]
    have hg : PairGuard s (words 14) f14 a.d2 a.d3 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
       by decide, by decide, by decide +kernel, avoids_of_continues cont14,
       cur.bt, by intro h; simp [f14] at h, hbase ▸ hL.2⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont14 res (by rw [res.pc, hpc]; exact pcAt_step base entry 14)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 9 a.d2).setIfInBounds 10 a.d3 := res.gpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' res.frame,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [res.flags.2.2.1]; exact hC,
      framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))⟩
  | 15 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csinc cur.ready (regGuardOfCursor cur (by decide +kernel) cont15)
      f15 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont15 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 15)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : selectU true false (Csinc.operands f15) (projRegs s) = highFlag (h1 a) := by
      rw [f15, csinc_hs_val s cur.ready.el 8#5 8#5 (by decide), hC]
      simp only [BitVec.toNat_ofNat]; rw [hx8]
      exact borrowPropStep a.d1 scH1 (h0 a)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 16 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hm16 : (Bitfield.masks f16).isSome = true := by decide +kernel
    obtain ⟨t, _, _, res⟩ := sbfm cur.ready (regGuardOfCursor cur (by decide +kernel) cont16)
      f16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm16
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont16 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 16)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : bitfieldG true true f16 ((Bitfield.masks f16).get hm16).1 ((Bitfield.masks f16).get hm16).2 (gprVec (projRegs s)) = highFlag (h1 a) :=
      sbfm63_highFlag s 8#5 8#5 (by decide) hm16 (h1 a) hx8
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 17 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := orn cur.ready (regGuardOfCursor cur (by decide +kernel) cont17)
      f17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont17 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 17)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : logicalValue .LogicalOp_ORR true (Orn.operands f17) s = ~~~a.d2 := by
      rw [f17, orn64_xzr_val s 9#5 9#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hx9]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 18 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont18)
      f18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont18 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 18)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := addsShift64_val_c s 8#5 9#5 31#5 (by decide) (by decide)
    have hC : t.regs.PSTATE.C = addCarry64 (highFlag (h1 a)) (~~~a.d2) := by
      rw [res.out.2.2.1.2.2.1, f18, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx8, hx9]
    have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hg, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hg, gpr_set_ne (by decide) (by decide), hx10],
      hC, framePreserved_set hFr res.out.2.2.2.1 hg (Or.inr rfl)⟩
  | 19 =>
    intro s hAt ⟨hL, hx8, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csinc cur.ready (regGuardOfCursor cur (by decide +kernel) cont19)
      f19 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont19 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 19)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : selectU true false (Csinc.operands f19) (projRegs s) = highFlag (h2 a) := by
      rw [f19, csinc_hs_val s cur.ready.el 8#5 8#5 (by decide), hC]
      simp only [BitVec.toNat_ofNat]; rw [hx8]
      exact borrowPropStepMax a.d2 (h1 a)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 20 =>
    intro s hAt ⟨hL, hx8, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hm20 : (Bitfield.masks f20).isSome = true := by decide +kernel
    obtain ⟨t, _, _, res⟩ := sbfm cur.ready (regGuardOfCursor cur (by decide +kernel) cont20)
      f20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm20
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont20 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 20)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : bitfieldG true true f20 ((Bitfield.masks f20).get hm20).1 ((Bitfield.masks f20).get hm20).2 (gprVec (projRegs s)) = highFlag (h2 a) :=
      sbfm63_highFlag s 8#5 8#5 (by decide) hm20 (h2 a) hx8
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 21 =>
    intro s hAt ⟨hL, hx8, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := subsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont21)
      f21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont21 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 21)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := subsShift64_val_cz s 8#5 10#5 9#5 (by decide) (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1
    rw [f21, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx8, hx10] at hgpr
    have hC : t.regs.PSTATE.C = subCarry64 (highFlag (h2 a)) a.d3 := by
      rw [res.out.2.2.1.2.2.1, f21, hfl.2.1]; simp only [BitVec.toNat_ofNat]; rw [hx8, hx10]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 22 =>
    intro s hAt ⟨hL, hx8, hx9, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movn cur.ready (regGuardOfCursor cur (by decide +kernel) cont22)
      f22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont22 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 22)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_N f22 (gprVec (projRegs s)) = scH3 := by
      rw [f22, movn64_eq]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [res.out.2.2.1.2.2.1, userNZCV_C s cur.ready.el]; exact hC,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 23 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := sbc cur.ready (regGuardOfCursor cur (by decide +kernel) cont23)
      f23 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont23 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 23)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (carryResult true (AddSubCarry.Sbc.operands f23) (projRegs s)).1 =
        (if subCarry64 (highFlag (h2 a)) a.d3 = 1#1 then highFlag (h2 a) else highFlag (h2 a) - 1#64) := by
      rw [f23, sbc64_xn_xzr s cur.ready.el 8#5 8#5 (by decide), hC]; simp only [BitVec.toNat_ofNat]; rw [hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 24 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont24)
      f24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont24 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 24)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := addsShift64_val_c s 9#5 10#5 31#5 (by decide) (by decide)
    have hC : t.regs.PSTATE.C = addCarry64 (highFlag (h2 a) - a.d3) scH3 := by
      rw [res.out.2.2.1.2.2.1, f24, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx9, hx10]
    have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hg, gpr_set_ne (by decide) (by decide), hx8],
      hC, framePreserved_set hFr res.out.2.2.2.1 hg (Or.inr rfl)⟩
  | 25 =>
    intro s hAt ⟨hL, hx8, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csinc cur.ready (regGuardOfCursor cur (by decide +kernel) cont25)
      f25 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont25 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 25)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : selectU true false (Csinc.operands f25) (projRegs s) = highFlag (h3 a) := by
      rw [f25, csinc_hs_val s cur.ready.el 8#5 8#5 (by decide), hC]
      simp only [BitVec.toNat_ofNat]; rw [hx8]
      exact borrowPropStep a.d3 scH3 (h2 a)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 26 =>
    intro s hAt ⟨hL, hx8, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hm26 : (Bitfield.masks f26).isSome = true := by decide +kernel
    obtain ⟨t, _, _, res⟩ := ubfm cur.ready (regGuardOfCursor cur (by decide +kernel) cont26)
      f26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm26
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont26 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 26)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : bitfieldG false true f26 ((Bitfield.masks f26).get hm26).1 ((Bitfield.masks f26).get hm26).2 (gprVec (projRegs s)) = (if h3 a then 1#64 else 0#64) :=
      ubfm63_highFlag s 8#5 0#5 (by decide) hm26 (h3 a) hx8
    have hfin : (if h3 a then 1#64 else 0#64) = (if a.val > scH then 1#64 else 0#64) := by
      rw [h3_eq_is_high]; by_cases hgt : a.val > scH <;> simp [hgt]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 0 _ := res.out.2.1; rw [hv, hfin] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | i + 27 => exact absurd hi (by change ¬ (i + 27 + 1 < 28); omega)

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScIsHigh
end
