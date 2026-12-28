/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsCanonical
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsCanonicalWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Common
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Checks
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
public import CertiFFI.Card.Walk.Immediate
public import CertiFFI.Card.Walk.Movk
public import CertiFFI.Card.Walk.Adds
public import CertiFFI.Card.Walk.AddSubCarry
public import CertiFFI.Card.Walk.BitfieldMore
public import CertiFFI.Card.Walk.Ubfm
public import CertiFFI.Card.Walk.Csel

open IsaWitness.Release.Export.KitL1 (bitfieldG gprVec moveWideG userNZCV)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScIsCanonical

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsCanonical
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsCanonicalWalk
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Checks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore IsaWitness.Forms.Impl.Forms.Conditional
open Sail ArmFull

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-! ## Pure carry-propagation algebra for `ct_sc_is_canonical` -/

private def carryFlag (b : Bool) : BitVec 64 := if b then 0#64 else -1#64

private theorem carryPropStep (d K : BitVec 64) (hK : K.toNat + 1 < 2^64) (b : Bool) :
    let x8 := carryFlag b
    let sum := d + x8
    let ca := addCarry64 d x8
    let x8' := if ca = 1#1 then x8 + 1#64 else x8
    let cb := addCarry64 sum (K + 1#64)
    let x8'' := if cb = 1#1 then x8' else x8' - 1#64
    x8'' = carryFlag (decide (d.toNat + K.toNat + (if b then 1 else 0) ≥ 2^64)) := by
  have hd := d.isLt
  have hKv := K.isLt
  have hK1 : (K + 1#64).toNat = K.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  cases b
  · simp only [carryFlag, Bool.false_eq_true, ↓reduceIte, addCarry64]
    have hm1 : (-1#64 : BitVec 64).toNat = 2^64 - 1 := by decide
    by_cases hd0 : d.toNat = 0
    · have hdeq : d = 0#64 := BitVec.eq_of_toNat_eq hd0
      subst hdeq
      have hca : (if (0#64 : BitVec 64).toNat + (-1#64 : BitVec 64).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by decide
      have hsum : ((0#64 : BitVec 64) + -1#64).toNat = 2^64 - 1 := by decide
      have hcb : (if ((0#64 : BitVec 64) + -1#64).toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
        rw [hsum, hK1]; rw [ite_eq_left (by omega)]
      rw [hca, hcb]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
      have hge : ¬ ((0#64 : BitVec 64).toNat + K.toNat + 0 ≥ 2^64) := by simp only [BitVec.toNat_ofNat]; omega
      rw [decide_eq_false hge]; rfl
    · have hca : (if d.toNat + (-1#64 : BitVec 64).toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
        rw [hm1]; rw [ite_eq_left (by omega)]
      have hsum : (d + -1#64).toNat = d.toNat - 1 := by
        rw [BitVec.toNat_add, hm1]; omega
      rw [hca]; simp only [↓reduceIte, show (-1#64 : BitVec 64) + 1#64 = 0#64 by decide]
      by_cases hge : d.toNat + K.toNat ≥ 2^64
      · have hcb : (if (d + -1#64).toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
          rw [hsum, hK1]; rw [ite_eq_left (by omega)]
        rw [hcb]; simp [hge]
      · have hcb : (if (d + -1#64).toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
          rw [hsum, hK1]; rw [ite_eq_right (by omega)]
        rw [hcb]; simp [hge]
  · simp only [carryFlag, ↓reduceIte, addCarry64]
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    have hca : (if d.toNat + (0#64 : BitVec 64).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
      rw [h0]; rw [ite_eq_right (by omega)]
    have hsum : d + 0#64 = d := BitVec.add_zero d
    rw [hca, hsum]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
    by_cases hge : d.toNat + K.toNat + 1 ≥ 2^64
    · have hcb : (if d.toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
        rw [hK1]; rw [ite_eq_left (by omega)]
      rw [hcb]; simp [hge]
    · have hcb : (if d.toNat + (K + 1#64).toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
        rw [hK1]; rw [ite_eq_right (by omega)]
      rw [hcb]; simp [hge]

private def b0 (a : Limbs4) : Bool := decide (a.d0.toNat + scC0.toNat ≥ 2^64)
private def b1 (a : Limbs4) : Bool :=
  decide (a.d1.toNat + scC1.toNat + (if b0 a then 1 else 0) ≥ 2^64)
private def b2 (a : Limbs4) : Bool :=
  decide (a.d2.toNat + scC2.toNat + (if b1 a then 1 else 0) ≥ 2^64)
private def b3 (a : Limbs4) : Bool :=
  decide (a.d3.toNat + 0 + (if b2 a then 1 else 0) ≥ 2^64)

private theorem b3_eq_not_canonical (a : Limbs4) :
    b3 a = decide (¬ (a.val < scN)) := by
  have h0 := a.d0.isLt; have h1 := a.d1.isLt; have h2 := a.d2.isLt; have h3 := a.d3.isLt
  have hC0 : scC0.toNat = 0x402DA1732FC9BEBF := by decide
  have hC1 : scC1.toNat = 0x4551231950B75FC4 := by decide
  have hC2 : scC2.toNat = 1 := by decide
  have hN : scN = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 := by decide
  unfold b3 b2 b1 b0 Limbs4.val
  rw [hC0, hC1, hC2, hN]
  by_cases c0 : a.d0.toNat + 0x402DA1732FC9BEBF ≥ 2^64
  · simp only [c0, decide_true, ↓reduceIte]
    by_cases c1 : a.d1.toNat + 0x4551231950B75FC4 + 1 ≥ 2^64
    · simp only [c1, decide_true, ↓reduceIte]
      by_cases c2 : a.d2.toNat + 1 + 1 ≥ 2^64
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : a.d3.toNat + 0 + 1 ≥ 2^64 <;> simp [c3] <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp; omega
    · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : a.d2.toNat + 1 + 0 ≥ 2^64
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : a.d3.toNat + 0 + 1 ≥ 2^64 <;> simp [c3] <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp; omega
  · simp only [c0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : a.d1.toNat + 0x4551231950B75FC4 + 0 ≥ 2^64
    · simp only [c1, decide_true, ↓reduceIte]
      by_cases c2 : a.d2.toNat + 1 + 1 ≥ 2^64
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : a.d3.toNat + 0 + 1 ≥ 2^64 <;> simp [c3] <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp; omega
    · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : a.d2.toNat + 1 + 0 ≥ 2^64
      · simp only [c2, decide_true, ↓reduceIte]
        by_cases c3 : a.d3.toNat + 0 + 1 ≥ 2^64 <;> simp [c3] <;> omega
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp; omega

private theorem masks_63_63 (rn rd : BitVec 5)
    (hm : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).isSome = true) :
    ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).1 = -1#64 ∧
    ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).2 = 1#64 := by
  have hmap : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, 0#5, 0#5⟩).map (fun p => (p.1.toNat, p.2.toNat)) =
      some (18446744073709551615, 1) := by decide +kernel
  have hsome : Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, 0#5, 0#5⟩ = some (-1#64, 1#64) := by
    cases h : Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, 0#5, 0#5⟩ with
    | none => simp [h] at hmap
    | some p =>
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      congr 1; exact Prod.ext (BitVec.eq_of_toNat_eq hmap.1) (BitVec.eq_of_toNat_eq hmap.2)
  have hsome' : Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩ = some (-1#64, 1#64) := hsome
  have hget : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm = (-1#64, 1#64) := by
    have aux : ∀ {α : Type} {o : Option α} (h : o.isSome = true) {v : α}, o = some v → o.get h = v := by
      intro _ o h v hv; subst hv; rfl
    exact aux hm hsome'
  rw [hget]; exact ⟨rfl, rfl⟩

private theorem userNZCV_C (s : State) (hel : s.regs.PSTATE.EL = 0#2) :
    Sail.BitVec.extractLsb (userNZCV (projRegs s)) 1 1 = s.regs.PSTATE.C := by
  unfold userNZCV; simp only [projRegs, hel, beq_self_eq_true, ↓reduceIte]
  have bit1 : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := fun b => by
    have h := b.isLt; by_cases h0 : b.toNat = 0
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq (by change b.toNat = 1; omega)
  rcases bit1 s.regs.PSTATE.N with hn | hn <;> rcases bit1 s.regs.PSTATE.Z with hz | hz <;>
    rcases bit1 s.regs.PSTATE.C with hc | hc <;> rcases bit1 s.regs.PSTATE.V with hv | hv <;>
    rw [hn, hz, hc, hv] <;> decide

private theorem sbfm63_carryFlag (s : State) (rn rd : BitVec 5) (ln : rn.toNat < 31)
    (hm : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).isSome = true)
    (b : Bool) (hs : s.regs.gpr[rn.toNat]'ln = carryFlag b) :
    bitfieldG true true ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).1
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).2
      (gprVec (projRegs s)) = carryFlag b := by
  obtain ⟨hwm, htm⟩ := masks_63_63 rn rd hm
  rw [bitfield64_inzero_eq s true 63#6 63#6 rn rd ln hm (carryFlag b) (-1#64) 1#64 hs hwm htm]
  cases b <;> (apply BitVec.eq_of_toNat_eq; decide +kernel)

private theorem ubfm63_carryFlag (s : State) (rn rd : BitVec 5) (ln : rn.toNat < 31)
    (hm : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).isSome = true)
    (b : Bool) (hs : s.regs.gpr[rn.toNat]'ln = carryFlag b) :
    bitfieldG false true ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).1
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).2
      (gprVec (projRegs s)) = if b then 0#64 else 1#64 := by
  obtain ⟨hwm, htm⟩ := masks_63_63 rn rd hm
  rw [bitfield64_inzero_eq s false 63#6 63#6 rn rd ln hm (carryFlag b) (-1#64) 1#64 hs hwm htm]
  cases b <;> (apply BitVec.eq_of_toNat_eq; decide +kernel)

/-! ## Cached `Continues` and instruction field literals for steps 0..27 -/

private theorem cont0  : Continues (words 0)  := rcMovz.cont (by decide +kernel) (by decide +kernel)
private theorem cont1  : Continues (words 1)  := continues_mem_of_decide (words 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont2  : Continues (words 2)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont3  : Continues (words 3)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont4  : Continues (words 4)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont5  : Continues (words 5)  := rcAddsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont6  : Continues (words 6)  := rcSbc.cont (by decide +kernel) (by decide +kernel)
private theorem cont7  : Continues (words 7)  := rcSbfm.cont (by decide +kernel) (by decide +kernel)
private theorem cont8  : Continues (words 8)  := rcAddsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont9  : Continues (words 9)  := rcMovz.cont (by decide +kernel) (by decide +kernel)
private theorem cont10 : Continues (words 10) := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont11 : Continues (words 11) := rcCsinc.cont (by decide +kernel) (by decide +kernel)
private theorem cont12 : Continues (words 12) := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont13 : Continues (words 13) := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont14 : Continues (words 14) := rcAddsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont15 : Continues (words 15) := continues_mem_of_decide (words 15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont16 : Continues (words 16) := rcSbc.cont (by decide +kernel) (by decide +kernel)
private theorem cont17 : Continues (words 17) := rcSbfm.cont (by decide +kernel) (by decide +kernel)
private theorem cont18 : Continues (words 18) := rcAddsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont19 : Continues (words 19) := rcCsinc.cont (by decide +kernel) (by decide +kernel)
private theorem cont20 : Continues (words 20) := rcAddsImm.cont (by decide +kernel) (by decide +kernel)
private theorem cont21 : Continues (words 21) := rcSbc.cont (by decide +kernel) (by decide +kernel)
private theorem cont22 : Continues (words 22) := rcSbfm.cont (by decide +kernel) (by decide +kernel)
private theorem cont23 : Continues (words 23) := rcAddsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont24 : Continues (words 24) := rcCsinc.cont (by decide +kernel) (by decide +kernel)
private theorem cont25 : Continues (words 25) := rcAddsImm.cont (by decide +kernel) (by decide +kernel)
private theorem cont26 : Continues (words 26) := rcSbc.cont (by decide +kernel) (by decide +kernel)
private theorem cont27 : Continues (words 27) := rcUbfm.cont (by decide +kernel) (by decide +kernel)

private def f0  : MoveWide.Fields        := ⟨1#1, 0#2, 48831#16, 9#5⟩
private def f1  : LdpOffset.Fields       := ⟨1#1, 0#7, 10#5, 0#5, 8#5⟩
private def f2  : MoveWide.Fields        := ⟨1#1, 1#2, 12233#16, 9#5⟩
private def f3  : MoveWide.Fields        := ⟨1#1, 2#2, 41331#16, 9#5⟩
private def f4  : MoveWide.Fields        := ⟨1#1, 3#2, 16429#16, 9#5⟩
private def f5  : AddSubShift.Fields     := ⟨1#1, 0#2, 9#5, 0#6, 8#5, 31#5⟩
private def f6  : AddSubCarry.Sbc.Fields := ⟨1#1, 31#5, 31#5, 8#5⟩
private def f7  : MaskImmediate.Fields   := ⟨1#1, 1#1, 63#6, 63#6, 8#5, 8#5⟩
private def f8  : AddSubShift.Fields     := ⟨1#1, 0#2, 8#5, 0#6, 10#5, 9#5⟩
private def f9  : MoveWide.Fields        := ⟨1#1, 0#2, 24517#16, 10#5⟩
private def f10 : MoveWide.Fields        := ⟨1#1, 1#2, 20663#16, 10#5⟩
private def f11 : Csinc.Fields           := ⟨1#1, 8#5, 3#4, 8#5, 8#5⟩
private def f12 : MoveWide.Fields        := ⟨1#1, 2#2, 8985#16, 10#5⟩
private def f13 : MoveWide.Fields        := ⟨1#1, 3#2, 17745#16, 10#5⟩
private def f14 : AddSubShift.Fields     := ⟨1#1, 0#2, 10#5, 0#6, 9#5, 31#5⟩
private def f15 : LdpOffset.Fields       := ⟨1#1, 2#7, 10#5, 0#5, 9#5⟩
private def f16 : AddSubCarry.Sbc.Fields := ⟨1#1, 31#5, 8#5, 8#5⟩
private def f17 : MaskImmediate.Fields   := ⟨1#1, 1#1, 63#6, 63#6, 8#5, 8#5⟩
private def f18 : AddSubShift.Fields     := ⟨1#1, 0#2, 8#5, 0#6, 9#5, 9#5⟩
private def f19 : Csinc.Fields           := ⟨1#1, 8#5, 3#4, 8#5, 8#5⟩
private def f20 : AddSubImm.Fields       := ⟨1#1, 31#5, 9#5, 2#12, 0#1⟩
private def f21 : AddSubCarry.Sbc.Fields := ⟨1#1, 31#5, 8#5, 8#5⟩
private def f22 : MaskImmediate.Fields   := ⟨1#1, 1#1, 63#6, 63#6, 8#5, 8#5⟩
private def f23 : AddSubShift.Fields     := ⟨1#1, 0#2, 8#5, 0#6, 10#5, 9#5⟩
private def f24 : Csinc.Fields           := ⟨1#1, 8#5, 3#4, 8#5, 8#5⟩
private def f25 : AddSubImm.Fields       := ⟨1#1, 31#5, 9#5, 1#12, 0#1⟩
private def f26 : AddSubCarry.Sbc.Fields := ⟨1#1, 31#5, 8#5, 8#5⟩
private def f27 : MaskImmediate.Fields   := ⟨1#1, 1#1, 63#6, 63#6, 8#5, 0#5⟩

/-! ## Step invariant -/

private def StepInv (g₀ : Vector (BitVec 64) 31) (sp₀ aPtr : BitVec 64) (a : Limbs4) : Nat → State → Prop
  | 0,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ FramePreserved g₀ sp₀ s
  | 1,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[9] = 0x000000000000BEBF#64 ∧ FramePreserved g₀ sp₀ s
  | 2,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x000000000000BEBF#64 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 3,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x000000002FC9BEBF#64 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 4,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x0000A1732FC9BEBF#64 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 5,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = scC0 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 6,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.PSTATE.C = (if b0 a then 1#1 else 0#1) ∧ FramePreserved g₀ sp₀ s
  | 7,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = carryFlag (b0 a) ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 8,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = carryFlag (b0 a) ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 9,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = carryFlag (b0 a) ∧ s.regs.gpr[9] = a.d1 + carryFlag (b0 a) ∧ s.regs.PSTATE.C = addCarry64 a.d1 (carryFlag (b0 a)) ∧ FramePreserved g₀ sp₀ s
  | 10, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = carryFlag (b0 a) ∧ s.regs.gpr[9] = a.d1 + carryFlag (b0 a) ∧ s.regs.gpr[10] = 0x0000000000005FC5#64 ∧ s.regs.PSTATE.C = addCarry64 a.d1 (carryFlag (b0 a)) ∧ FramePreserved g₀ sp₀ s
  | 11, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = carryFlag (b0 a) ∧ s.regs.gpr[9] = a.d1 + carryFlag (b0 a) ∧ s.regs.gpr[10] = 0x0000000050B75FC5#64 ∧ s.regs.PSTATE.C = addCarry64 a.d1 (carryFlag (b0 a)) ∧ FramePreserved g₀ sp₀ s
  | 12, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = (if addCarry64 a.d1 (carryFlag (b0 a)) = 1#1 then carryFlag (b0 a) + 1#64 else carryFlag (b0 a)) ∧ s.regs.gpr[9] = a.d1 + carryFlag (b0 a) ∧ s.regs.gpr[10] = 0x0000000050B75FC5#64 ∧ FramePreserved g₀ sp₀ s
  | 13, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = (if addCarry64 a.d1 (carryFlag (b0 a)) = 1#1 then carryFlag (b0 a) + 1#64 else carryFlag (b0 a)) ∧ s.regs.gpr[9] = a.d1 + carryFlag (b0 a) ∧ s.regs.gpr[10] = 0x0000231950B75FC5#64 ∧ FramePreserved g₀ sp₀ s
  | 14, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = (if addCarry64 a.d1 (carryFlag (b0 a)) = 1#1 then carryFlag (b0 a) + 1#64 else carryFlag (b0 a)) ∧ s.regs.gpr[9] = a.d1 + carryFlag (b0 a) ∧ s.regs.gpr[10] = scC1 + 1#64 ∧ FramePreserved g₀ sp₀ s
  | 15, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = (if addCarry64 a.d1 (carryFlag (b0 a)) = 1#1 then carryFlag (b0 a) + 1#64 else carryFlag (b0 a)) ∧ s.regs.PSTATE.C = addCarry64 (a.d1 + carryFlag (b0 a)) (scC1 + 1#64) ∧ FramePreserved g₀ sp₀ s
  | 16, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ s.regs.gpr[8] = (if addCarry64 a.d1 (carryFlag (b0 a)) = 1#1 then carryFlag (b0 a) + 1#64 else carryFlag (b0 a)) ∧ s.regs.gpr[9] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧ s.regs.PSTATE.C = addCarry64 (a.d1 + carryFlag (b0 a)) (scC1 + 1#64) ∧ FramePreserved g₀ sp₀ s
  | 17, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = carryFlag (b1 a) ∧ s.regs.gpr[9] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 18, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = carryFlag (b1 a) ∧ s.regs.gpr[9] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 19, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = carryFlag (b1 a) ∧ s.regs.gpr[9] = a.d2 + carryFlag (b1 a) ∧ s.regs.gpr[10] = a.d3 ∧ s.regs.PSTATE.C = addCarry64 a.d2 (carryFlag (b1 a)) ∧ FramePreserved g₀ sp₀ s
  | 20, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = (if addCarry64 a.d2 (carryFlag (b1 a)) = 1#1 then carryFlag (b1 a) + 1#64 else carryFlag (b1 a)) ∧ s.regs.gpr[9] = a.d2 + carryFlag (b1 a) ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 21, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = (if addCarry64 a.d2 (carryFlag (b1 a)) = 1#1 then carryFlag (b1 a) + 1#64 else carryFlag (b1 a)) ∧ s.regs.gpr[10] = a.d3 ∧ s.regs.PSTATE.C = addCarry64 (a.d2 + carryFlag (b1 a)) (scC2 + 1#64) ∧ FramePreserved g₀ sp₀ s
  | 22, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = carryFlag (b2 a) ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 23, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = carryFlag (b2 a) ∧ s.regs.gpr[10] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 24, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = carryFlag (b2 a) ∧ s.regs.gpr[9] = a.d3 + carryFlag (b2 a) ∧ s.regs.PSTATE.C = addCarry64 a.d3 (carryFlag (b2 a)) ∧ FramePreserved g₀ sp₀ s
  | 25, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = (if addCarry64 a.d3 (carryFlag (b2 a)) = 1#1 then carryFlag (b2 a) + 1#64 else carryFlag (b2 a)) ∧ s.regs.gpr[9] = a.d3 + carryFlag (b2 a) ∧ FramePreserved g₀ sp₀ s
  | 26, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = (if addCarry64 a.d3 (carryFlag (b2 a)) = 1#1 then carryFlag (b2 a) + 1#64 else carryFlag (b2 a)) ∧ s.regs.PSTATE.C = addCarry64 (a.d3 + carryFlag (b2 a)) (0#64 + 1#64) ∧ FramePreserved g₀ sp₀ s
  | 27, s => HasLimbs4 s aPtr a ∧ s.regs.gpr[8] = carryFlag (b3 a) ∧ FramePreserved g₀ sp₀ s
  | _,  s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = (if a.val < scN then 1#64 else 0#64) ∧ FramePreserved g₀ sp₀ s

/-! ## Main joined contract for `ct_sc_is_canonical` -/

theorem ct_sc_is_canonical_contract (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (aPtr : BitVec 64) (a : Limbs4) (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ FramePreserved g₀ sp₀ s)
      (fun s => HasLimbs4 s aPtr a ∧
        s.regs.gpr[0] = (if a.val < scN then 1#64 else 0#64) ∧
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
    have hv : moveWideG .MoveWideOp_Z f0 (gprVec (projRegs s)) = 0x000000000000BEBF#64 := by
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
    have hv : moveWideG .MoveWideOp_K f2 (gprVec (projRegs s)) = 0x000000002FC9BEBF#64 := by
      rw [f2, movk64_eq s 1#2 12233#16 9#5 (by decide) _ hx9]; decide +kernel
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
    have hv : moveWideG .MoveWideOp_K f3 (gprVec (projRegs s)) = 0x0000A1732FC9BEBF#64 := by
      rw [f3, movk64_eq s 2#2 41331#16 9#5 (by decide) _ hx9]; decide +kernel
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
    have hv : moveWideG .MoveWideOp_K f4 (gprVec (projRegs s)) = scC0 := by
      rw [f4, movk64_eq s 3#2 16429#16 9#5 (by decide) _ hx9]; decide +kernel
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
    obtain ⟨t, _, _, res⟩ := addsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont5)
      f5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont5 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 5)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := addsShift64_val_c s 8#5 9#5 31#5 (by decide) (by decide)
    have hC : t.regs.PSTATE.C = (if b0 a then 1#1 else 0#1) := by
      rw [res.out.2.2.1.2.2.1, f5, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx8, hx9]; simp [addCarry64, b0]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1; rw [hg, gpr_set_ne (by decide) (by decide), hx0],
      by have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1; rw [hg, gpr_set_ne (by decide) (by decide), hx10],
      hC, framePreserved_set hFr res.out.2.2.2.1 (res.out.2.1 : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _) (Or.inr rfl)⟩
  | 6 =>
    intro s hAt ⟨hL, hx0, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := sbc cur.ready (regGuardOfCursor cur (by decide +kernel) cont6)
      f6 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont6 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 6)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (carryResult true (AddSubCarry.Sbc.operands f6) (projRegs s)).1 = carryFlag (b0 a) := by
      rw [f6, sbc64_xzr_xzr s cur.ready.el 8#5, hC]; cases b0 a <;> decide
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 7 =>
    intro s hAt ⟨hL, hx0, hx8, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hm7 : (Bitfield.masks f7).isSome = true := by decide +kernel
    obtain ⟨t, _, _, res⟩ := sbfm cur.ready (regGuardOfCursor cur (by decide +kernel) cont7)
      f7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm7
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont7 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 7)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : bitfieldG true true f7 ((Bitfield.masks f7).get hm7).1 ((Bitfield.masks f7).get hm7).2 (gprVec (projRegs s)) = carryFlag (b0 a) :=
      sbfm63_carryFlag s 8#5 8#5 (by decide) hm7 (b0 a) hx8
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1
    rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 8 =>
    intro s hAt ⟨hL, hx0, hx8, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont8)
      f8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont8 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 8)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := addsShift64_val_c s 10#5 8#5 9#5 (by decide) (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [f8, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx10, hx8] at hgpr
    have hC : t.regs.PSTATE.C = addCarry64 a.d1 (carryFlag (b0 a)) := by
      rw [res.out.2.2.1.2.2.1, f8, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx10, hx8]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 9 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movz cur.ready (regGuardOfCursor cur (by decide +kernel) cont9)
      f9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont9 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 9)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_Z f9 (gprVec (projRegs s)) = 0x0000000000005FC5#64 := by
      rw [f9, movz64_eq]; decide +kernel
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
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont10)
      f10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont10 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 10)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f10 (gprVec (projRegs s)) = 0x0000000050B75FC5#64 := by
      rw [f10, movk64_eq s 1#2 20663#16 10#5 (by decide) _ hx10]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [res.out.2.2.1.2.2.1, userNZCV_C s cur.ready.el]; exact hC,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 11 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csinc cur.ready (regGuardOfCursor cur (by decide +kernel) cont11)
      f11 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont11 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 11)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv := csinc_hs_val s cur.ready.el 8#5 8#5 (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [f11, hv, hC] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx8] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 12 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont12)
      f12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont12 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 12)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f12 (gprVec (projRegs s)) = 0x0000231950B75FC5#64 := by
      rw [f12, movk64_eq s 2#2 8985#16 10#5 (by decide) _ hx10]; decide +kernel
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
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont13)
      f13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont13 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 13)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f13 (gprVec (projRegs s)) = scC1 + 1#64 := by
      rw [f13, movk64_eq s 3#2 17745#16 10#5 (by decide) _ hx10]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 14 =>
    intro s hAt ⟨hL, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont14)
      f14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont14 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 14)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := addsShift64_val_c s 9#5 10#5 31#5 (by decide) (by decide)
    have hC : t.regs.PSTATE.C = addCarry64 (a.d1 + carryFlag (b0 a)) (scC1 + 1#64) := by
      rw [res.out.2.2.1.2.2.1, f14, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx9, hx10]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1; rw [hg, gpr_set_ne (by decide) (by decide), hx0],
      by have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1; rw [hg, gpr_set_ne (by decide) (by decide), hx8],
      hC, framePreserved_set hFr res.out.2.2.2.1 (res.out.2.1 : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _) (Or.inr rfl)⟩
  | 15 =>
    intro s hAt ⟨hL, hx0, hx8, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f15.Rn s.regs + LdpOffset.offset f15 = aPtr + 16#64 := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f15 = 16#64 by decide]; simp [f15, hx0]
    have hg : PairGuard s (words 15) f15 a.d2 a.d3 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
       by decide, by decide, by decide +kernel, avoids_of_continues cont15,
       cur.bt, by intro h; simp [f15] at h, hbase ▸ hL.2⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont15 res (by rw [res.pc, hpc]; exact pcAt_step base entry 15)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 9 a.d2).setIfInBounds 10 a.d3 := res.gpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' res.frame,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [res.flags.2.2.1]; exact hC,
      framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))⟩
  | 16 =>
    intro s hAt ⟨hL, _, hx8, hx9, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := sbc cur.ready (regGuardOfCursor cur (by decide +kernel) cont16)
      f16 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont16 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 16)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (carryResult true (AddSubCarry.Sbc.operands f16) (projRegs s)).1 = carryFlag (b1 a) := by
      rw [f16, sbc64_xn_xzr s cur.ready.el 8#5 8#5 (by decide), hC]; simp only [BitVec.toNat_ofNat]; rw [hx8]
      exact carryPropStep a.d1 scC1 (by decide) (b0 a)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 17 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hm17 : (Bitfield.masks f17).isSome = true := by decide +kernel
    obtain ⟨t, _, _, res⟩ := sbfm cur.ready (regGuardOfCursor cur (by decide +kernel) cont17)
      f17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm17
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont17 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 17)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : bitfieldG true true f17 ((Bitfield.masks f17).get hm17).1 ((Bitfield.masks f17).get hm17).2 (gprVec (projRegs s)) = carryFlag (b1 a) :=
      sbfm63_carryFlag s 8#5 8#5 (by decide) hm17 (b1 a) hx8
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1
    rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 18 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont18)
      f18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont18 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 18)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := addsShift64_val_c s 9#5 8#5 9#5 (by decide) (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [f18, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx9, hx8] at hgpr
    have hC : t.regs.PSTATE.C = addCarry64 a.d2 (carryFlag (b1 a)) := by
      rw [res.out.2.2.1.2.2.1, f18, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx9, hx8]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 19 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csinc cur.ready (regGuardOfCursor cur (by decide +kernel) cont19)
      f19 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont19 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 19)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv := csinc_hs_val s cur.ready.el 8#5 8#5 (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [f19, hv, hC] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx8] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 20 =>
    intro s hAt ⟨hL, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsImm cur.ready (regGuardOfCursor cur (by decide +kernel) cont20)
      f20 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont20 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 20)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hC : t.regs.PSTATE.C = addCarry64 (a.d2 + carryFlag (b1 a)) (scC2 + 1#64) := by
      rw [res.out.2.2.1.2.2.1, f20, addsImm64_c s 31#5 9#5 2#12 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hx9]; rfl
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1; rw [hg, gpr_set_ne (by decide) (by decide), hx8],
      by have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1; rw [hg, gpr_set_ne (by decide) (by decide), hx10],
      hC, framePreserved_set hFr res.out.2.2.2.1 (res.out.2.1 : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _) (Or.inr rfl)⟩
  | 21 =>
    intro s hAt ⟨hL, hx8, hx10, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := sbc cur.ready (regGuardOfCursor cur (by decide +kernel) cont21)
      f21 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont21 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 21)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (carryResult true (AddSubCarry.Sbc.operands f21) (projRegs s)).1 = carryFlag (b2 a) := by
      rw [f21, sbc64_xn_xzr s cur.ready.el 8#5 8#5 (by decide), hC]; simp only [BitVec.toNat_ofNat]; rw [hx8]
      exact carryPropStep a.d2 scC2 (by decide) (b1 a)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 22 =>
    intro s hAt ⟨hL, hx8, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hm22 : (Bitfield.masks f22).isSome = true := by decide +kernel
    obtain ⟨t, _, _, res⟩ := sbfm cur.ready (regGuardOfCursor cur (by decide +kernel) cont22)
      f22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm22
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont22 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 22)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : bitfieldG true true f22 ((Bitfield.masks f22).get hm22).1 ((Bitfield.masks f22).get hm22).2 (gprVec (projRegs s)) = carryFlag (b2 a) :=
      sbfm63_carryFlag s 8#5 8#5 (by decide) hm22 (b2 a) hx8
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1
    rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 23 =>
    intro s hAt ⟨hL, hx8, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont23)
      f23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont23 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 23)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := addsShift64_val_c s 10#5 8#5 9#5 (by decide) (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [f23, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx10, hx8] at hgpr
    have hC : t.regs.PSTATE.C = addCarry64 a.d3 (carryFlag (b2 a)) := by
      rw [res.out.2.2.1.2.2.1, f23, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx10, hx8]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 24 =>
    intro s hAt ⟨hL, hx8, hx9, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csinc cur.ready (regGuardOfCursor cur (by decide +kernel) cont24)
      f24 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont24 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 24)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv := csinc_hs_val s cur.ready.el 8#5 8#5 (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [f24, hv, hC] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx8] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 25 =>
    intro s hAt ⟨hL, hx8, hx9, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsImm cur.ready (regGuardOfCursor cur (by decide +kernel) cont25)
      f25 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont25 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 25)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hC : t.regs.PSTATE.C = addCarry64 (a.d3 + carryFlag (b2 a)) (0#64 + 1#64) := by
      rw [res.out.2.2.1.2.2.1, f25, addsImm64_c s 31#5 9#5 1#12 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hx9]; rfl
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1; rw [hg, gpr_set_ne (by decide) (by decide), hx8],
      hC, framePreserved_set hFr res.out.2.2.2.1 (res.out.2.1 : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _) (Or.inr rfl)⟩
  | 26 =>
    intro s hAt ⟨hL, hx8, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := sbc cur.ready (regGuardOfCursor cur (by decide +kernel) cont26)
      f26 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont26 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 26)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (carryResult true (AddSubCarry.Sbc.operands f26) (projRegs s)).1 = carryFlag (b3 a) := by
      rw [f26, sbc64_xn_xzr s cur.ready.el 8#5 8#5 (by decide), hC]; simp only [BitVec.toNat_ofNat]; rw [hx8]
      exact carryPropStep a.d3 0#64 (by decide) (b2 a)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 27 =>
    intro s hAt ⟨hL, hx8, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hm27 : (Bitfield.masks f27).isSome = true := by decide +kernel
    obtain ⟨t, _, _, res⟩ := ubfm cur.ready (regGuardOfCursor cur (by decide +kernel) cont27)
      f27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm27
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont27 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 27)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : bitfieldG false true f27 ((Bitfield.masks f27).get hm27).1 ((Bitfield.masks f27).get hm27).2 (gprVec (projRegs s)) = (if b3 a then 0#64 else 1#64) :=
      ubfm63_carryFlag s 8#5 0#5 (by decide) hm27 (b3 a) hx8
    have hfin : (if b3 a then 0#64 else 1#64) = (if a.val < scN then 1#64 else 0#64) := by
      rw [b3_eq_not_canonical]; by_cases hlt : a.val < scN <;> simp [hlt]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 0 _ := res.out.2.1
    rw [hv, hfin] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | i + 28 => exact absurd hi (by change ¬ (i + 28 + 1 < 29); omega)

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScIsCanonical
end
