/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScNeg
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScNegWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.HalfOutput
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Checks
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.StpFlags
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
public import CertiFFI.Card.Walk.Immediate
public import CertiFFI.Card.Walk.Movk
public import CertiFFI.Card.Walk.Adds
public import CertiFFI.Card.Walk.Shift
public import CertiFFI.Card.Walk.AddSubCarry
public import CertiFFI.Card.Walk.BitfieldMore
public import CertiFFI.Card.Walk.Csel

open IsaWitness.Release.Export.KitL1 (bitfieldG gprVec moveWideG onGpr selectU)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScNeg

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitL1 CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScNeg
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScNegWalk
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

/-! ## Pure borrow-chain algebra for `ct_sc_neg` -/

private def negFlag (b : Bool) : BitVec 64 := if b then -1#64 else 0#64

private theorem borrowPropStep (d K : BitVec 64) (b : Bool) :
    let x := negFlag b
    let diff := x - d
    let ca := subCarry64 x d
    let x' := if ca = 1#1 then x else x - 1#64
    let cb := addCarry64 diff K
    let x'' := if cb = 1#1 then x' + 1#64 else x'
    x'' = negFlag (decide (d.toNat + (if b then 1 else 0) > K.toNat)) := by
  have hd := d.isLt; have hKv := K.isLt
  cases b
  · simp only [negFlag, Bool.false_eq_true, ↓reduceIte, subCarry64, addCarry64]
    by_cases hd0 : d.toNat = 0
    · have hdeq : d = 0#64 := BitVec.eq_of_toNat_eq hd0
      subst hdeq
      have hca : (if (0#64 : BitVec 64).toNat ≤ (0#64 : BitVec 64).toNat then 1#1 else 0#1) = 1#1 := by decide
      have hdiff : (0#64 : BitVec 64) - 0#64 = 0#64 := by decide
      have hcb : (if (0#64 : BitVec 64).toNat + K.toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
        simp only [BitVec.toNat_ofNat]; rw [ite_eq_right (by omega)]
      rw [hca, hdiff, hcb]; simp only [↓reduceIte, show (0#1 = 1#1) = False by decide]
      have hgt : ¬ ((0#64 : BitVec 64).toNat + 0 > K.toNat) := by simp only [BitVec.toNat_ofNat]; omega
      rw [decide_eq_false hgt]; rfl
    · have hca : (if d.toNat ≤ (0#64 : BitVec 64).toNat then 1#1 else 0#1) = 0#1 := by
        simp only [BitVec.toNat_ofNat]; rw [ite_eq_right (by omega)]
      have hdiff : (0#64 - d).toNat = 2^64 - d.toNat := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      rw [hca]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
      have hm1 : (0#64 : BitVec 64) - 1#64 = -1#64 := by decide
      rw [hm1]
      by_cases hgt : d.toNat > K.toNat
      · have hcb : (if (0#64 - d).toNat + K.toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
          rw [hdiff]; rw [ite_eq_right (by omega)]
        rw [hcb]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
        have hgt0 : d.toNat + 0 > K.toNat := by omega
        rw [decide_eq_true hgt0]; rfl
      · have hcb : (if (0#64 - d).toNat + K.toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
          rw [hdiff]; rw [ite_eq_left (by omega)]
        rw [hcb]; simp only [↓reduceIte, show (-1#64 : BitVec 64) + 1#64 = 0#64 by decide]
        have hgt0 : ¬ (d.toNat + 0 > K.toNat) := by omega
        rw [decide_eq_false hgt0]; rfl
  · simp only [negFlag, ↓reduceIte, subCarry64, addCarry64]
    have hm1 : (-1#64 : BitVec 64).toNat = 2^64 - 1 := by decide
    have hca : (if d.toNat ≤ (-1#64 : BitVec 64).toNat then 1#1 else 0#1) = 1#1 := by
      rw [hm1]; rw [ite_eq_left (by omega)]
    have hdiff : (-1#64 - d).toNat = 2^64 - 1 - d.toNat := by
      rw [BitVec.toNat_sub, hm1]; omega
    rw [hca]; simp only [↓reduceIte]
    by_cases hgt : d.toNat + 1 > K.toNat
    · have hcb : (if (-1#64 - d).toNat + K.toNat ≥ 2^64 then 1#1 else 0#1) = 0#1 := by
        rw [hdiff]; rw [ite_eq_right (by omega)]
      rw [hcb]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
      rw [decide_eq_true hgt]; rfl
    · have hcb : (if (-1#64 - d).toNat + K.toNat ≥ 2^64 then 1#1 else 0#1) = 1#1 := by
        rw [hdiff]; rw [ite_eq_left (by omega)]
      rw [hcb]; simp only [↓reduceIte, show (-1#64 : BitVec 64) + 1#64 = 0#64 by decide]
      rw [decide_eq_false hgt]; rfl

private theorem borrowPropStep2 (d : BitVec 64) (b : Bool) :
    let x := negFlag b
    let diff := x - d
    let ca := subCarry64 x d
    let x' := if ca = 1#1 then x else x - 1#64
    let cb := subCarry64 diff 2#64
    let x'' := if cb = 1#1 then x' + 1#64 else x'
    x'' = negFlag (decide (d.toNat + (if b then 1 else 0) > scN2.toNat)) := by
  have hscN2 : scN2.toNat = 2^64 - 2 := by decide
  have hcb_eq : ∀ v : BitVec 64, subCarry64 v 2#64 = addCarry64 v scN2 := by
    intro v; have hv := v.isLt
    unfold subCarry64 addCarry64; rw [hscN2]; simp only [BitVec.toNat_ofNat]
    by_cases h : 2 ≤ v.toNat
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  simpa only [hcb_eq] using borrowPropStep d scN2 b

private def nb0 (a : Limbs4) : Bool := decide (a.d0.toNat > scN0.toNat)
private def nb1 (a : Limbs4) : Bool := decide (a.d1.toNat + (if nb0 a then 1 else 0) > scN1.toNat)
private def nb2 (a : Limbs4) : Bool := decide (a.d2.toNat + (if nb1 a then 1 else 0) > scN2.toNat)

private def nd0 (a : Limbs4) : BitVec 64 := scN0 - a.d0
private def nd1 (a : Limbs4) : BitVec 64 := (negFlag (nb0 a) - a.d1) + scN1
private def nd2 (a : Limbs4) : BitVec 64 := (negFlag (nb1 a) - a.d2) - 2#64
private def nd3 (a : Limbs4) : BitVec 64 := ~~~a.d3 + negFlag (nb2 a)

private theorem negLimbs_val {a : Limbs4} (ha : a.val < scN) :
    (Limbs4.mk (nd0 a) (nd1 a) (nd2 a) (nd3 a)).val = scN - a.val := by
  have h0 := a.d0.isLt; have h1 := a.d1.isLt; have h2 := a.d2.isLt; have h3 := a.d3.isLt
  have hN0 : scN0.toNat = 0xBFD25E8CD0364141 := by decide
  have hN1 : scN1.toNat = 0xBAAEDCE6AF48A03B := by decide
  have hN2 : scN2.toNat = 0xFFFFFFFFFFFFFFFE := by decide
  have hN : scN = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 := by decide
  have hm1 : (-1#64 : BitVec 64).toNat = 2^64 - 1 := by decide
  have hnot3 : (~~~a.d3).toNat = 2^64 - 1 - a.d3.toNat := BitVec.toNat_not
  have e0 : (nd0 a).toNat + a.d0.toNat = scN0.toNat + (if nb0 a then 2^64 else 0) := by
    unfold nd0 nb0; rw [BitVec.toNat_sub]
    by_cases c : a.d0.toNat > scN0.toNat <;> simp [c] <;> omega
  have e1 : (nd1 a).toNat + a.d1.toNat + (if nb0 a then 1 else 0) =
      scN1.toNat + (if nb1 a then 2^64 else 0) := by
    unfold nd1 nb1 negFlag
    cases h : nb0 a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : (0#64 - a.d1).toNat = if a.d1.toNat = 0 then 0 else 2^64 - a.d1.toNat := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; by_cases hz : a.d1.toNat = 0 <;> simp [hz] <;> omega
      rw [BitVec.toNat_add, hsub, hN1]
      simp only [Nat.add_zero]; by_cases hz : a.d1.toNat = 0 <;> by_cases c : a.d1.toNat > 0xBAAEDCE6AF48A03B <;> simp [hz, c] <;> omega
    · simp only [↓reduceIte]
      have hsub : (-1#64 - a.d1).toNat = 2^64 - 1 - a.d1.toNat := by
        rw [BitVec.toNat_sub, hm1]; omega
      rw [BitVec.toNat_add, hsub, hN1]
      by_cases c : a.d1.toNat + 1 > 0xBAAEDCE6AF48A03B <;> simp [c] <;> omega
  have e2 : (nd2 a).toNat + a.d2.toNat + (if nb1 a then 1 else 0) =
      scN2.toNat + (if nb2 a then 2^64 else 0) := by
    unfold nd2 nb2 negFlag
    cases h : nb1 a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : (0#64 - a.d2).toNat = if a.d2.toNat = 0 then 0 else 2^64 - a.d2.toNat := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; by_cases hz : a.d2.toNat = 0 <;> simp [hz] <;> omega
      rw [BitVec.toNat_sub, hsub, hN2]; simp only [BitVec.toNat_ofNat]
      simp only [Nat.add_zero]; by_cases hz : a.d2.toNat = 0 <;> by_cases c : a.d2.toNat > 0xFFFFFFFFFFFFFFFE <;> simp [hz, c] <;> omega
    · simp only [↓reduceIte]
      have hsub : (-1#64 - a.d2).toNat = 2^64 - 1 - a.d2.toNat := by
        rw [BitVec.toNat_sub, hm1]; omega
      rw [BitVec.toNat_sub, hsub, hN2]; simp only [BitVec.toNat_ofNat]
      by_cases c : a.d2.toNat + 1 > 0xFFFFFFFFFFFFFFFE <;> simp [c] <;> omega
  have hnb2_lt : a.d3.toNat + (if nb2 a then 1 else 0) ≤ 2^64 - 1 := by
    unfold Limbs4.val at ha
    simp only [nb2, nb1, nb0, hN0, hN1, hN2] at *
    rw [hN] at ha
    by_cases c0 : a.d0.toNat > 0xBFD25E8CD0364141
    · simp only [c0, decide_true, ↓reduceIte] at *
      by_cases c1 : a.d1.toNat + 1 > 0xBAAEDCE6AF48A03B
      · simp only [c1, decide_true, ↓reduceIte] at *
        by_cases c2 : a.d2.toNat + 1 > 0xFFFFFFFFFFFFFFFE
        · simp only [c2, decide_true, ↓reduceIte]; omega
        · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte] at *
        by_cases c2 : a.d2.toNat + 0 > 0xFFFFFFFFFFFFFFFE
        · simp only [c2, decide_true, ↓reduceIte]; omega
        · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [c0, decide_false, Bool.false_eq_true, ↓reduceIte] at *
      by_cases c1 : a.d1.toNat + 0 > 0xBAAEDCE6AF48A03B
      · simp only [c1, decide_true, ↓reduceIte] at *
        by_cases c2 : a.d2.toNat + 1 > 0xFFFFFFFFFFFFFFFE
        · simp only [c2, decide_true, ↓reduceIte]; omega
        · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte] at *
        by_cases c2 : a.d2.toNat + 0 > 0xFFFFFFFFFFFFFFFE
        · simp only [c2, decide_true, ↓reduceIte]; omega
        · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have e3 : (nd3 a).toNat + a.d3.toNat + (if nb2 a then 1 else 0) = 2^64 - 1 := by
    unfold nd3 negFlag
    cases h : nb2 a
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnb2_lt ⊢
      rw [BitVec.add_zero, hnot3]; omega
    · rw [h] at hnb2_lt; simp only [↓reduceIte] at hnb2_lt ⊢
      rw [BitVec.toNat_add, hnot3, hm1]; omega
  simp only [Limbs4.val] at ha ⊢
  rw [hN0] at e0; rw [hN1] at e1; rw [hN2] at e2
  rw [hN] at ha ⊢
  cases hb0 : nb0 a <;> cases hb1 : nb1 a <;> cases hb2 : nb2 a <;> simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at e0 e1 e2 e3 <;> omega

private theorem negLimbs_eq_scNeg {a : Limbs4} (ha : a.val < scN) :
    (if a.val = 0 then Limbs4.zero else Limbs4.mk (nd0 a) (nd1 a) (nd2 a) (nd3 a)) = scNeg a := by
  apply Limbs4.eq_of_val_eq
  have hcan : ScLimbs.Canonical a := by unfold ScLimbs.Canonical; rw [ScLimbs.toNat_eq_val]; exact ha
  have hspec := (scNeg_spec hcan).1
  rw [ScLimbs.toNat_eq_val, ScLimbs.toNat_eq_val] at hspec
  rw [hspec]
  by_cases h0 : a.val = 0
  · simp [h0, Limbs4.zero_val]
  · simp only [h0, ↓reduceIte, negLimbs_val ha]
    rw [Nat.mod_eq_of_lt (by omega)]

private theorem or4_zero_iff (a : Limbs4) :
    ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) = 0#64 ↔ a.val = 0 := by
  have hcomm : ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) =
      (((a.d0 ||| a.d1) ||| a.d2) ||| a.d3) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_or]; cases a.d0.getLsbD k <;> cases a.d1.getLsbD k <;>
      cases a.d2.getLsbD k <;> cases a.d3.getLsbD k <;> rfl
  rw [hcomm, or4_eq_zero_iff]
  unfold Limbs4.val
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; simp [h0, h1, h2, h3]
  · intro h
    have h0 : a.d0.toNat = 0 := by omega
    have h1 : a.d1.toNat = 0 := by omega
    have h2 : a.d2.toNat = 0 := by omega
    have h3 : a.d3.toNat = 0 := by omega
    exact ⟨BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1,
           BitVec.eq_of_toNat_eq h2, BitVec.eq_of_toNat_eq h3⟩

private theorem sbfm63_negFlag (s : State) (rn rd : BitVec 5) (ln : rn.toNat < 31)
    (hm : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).isSome = true)
    (b : Bool) (hs : s.regs.gpr[rn.toNat]'ln = negFlag b) :
    bitfieldG true true ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).1
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).2
      (gprVec (projRegs s)) = negFlag b := by
  obtain ⟨hwm, htm⟩ := masks_63_63 rn rd hm
  rw [bitfield64_inzero_eq s true 63#6 63#6 rn rd ln hm (negFlag b) (-1#64) 1#64 hs hwm htm]
  cases b <;> (apply BitVec.eq_of_toNat_eq; decide +kernel)

private theorem sshift63_negFlag (b : Bool) : (negFlag b).sshiftRight 63 = negFlag b := by
  cases b <;> decide

/-! ## Cached `Continues` and field literals for steps 0..32 -/

private theorem cont0  : Continues (words 0)  := rcMovz.cont (by decide +kernel) (by decide +kernel)
private theorem cont1  : Continues (words 1)  := continues_mem_of_decide (words 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont2  : Continues (words 2)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont3  : Continues (words 3)  := rcMovz.cont (by decide +kernel) (by decide +kernel)
private theorem cont4  : Continues (words 4)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont5  : Continues (words 5)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont6  : Continues (words 6)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont7  : Continues (words 7)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont8  : Continues (words 8)  := rcSubsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont9  : Continues (words 9)  := rcMovk.cont (by decide +kernel) (by decide +kernel)
private theorem cont10 : Continues (words 10) := rcOrr.cont (by decide +kernel) (by decide +kernel)
private theorem cont11 : Continues (words 11) := rcSbc.cont (by decide +kernel) (by decide +kernel)
private theorem cont12 : Continues (words 12) := rcSubsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont13 : Continues (words 13) := rcSbc.cont (by decide +kernel) (by decide +kernel)
private theorem cont14 : Continues (words 14) := rcAddsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont15 : Continues (words 15) := rcCsinc.cont (by decide +kernel) (by decide +kernel)
private theorem cont16 : Continues (words 16) := continues_mem_of_decide (words 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont17 : Continues (words 17) := rcSbfm.cont (by decide +kernel) (by decide +kernel)
private theorem cont18 : Continues (words 18) := rcOrr.cont (by decide +kernel) (by decide +kernel)
private theorem cont19 : Continues (words 19) := rcSubsShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont20 : Continues (words 20) := rcOrr.cont (by decide +kernel) (by decide +kernel)
private theorem cont21 : Continues (words 21) := rcSbc.cont (by decide +kernel) (by decide +kernel)
private theorem cont22 : Continues (words 22) := rcSubsImm.cont (by decide +kernel) (by decide +kernel)
private theorem cont23 : Continues (words 23) := rcCsinc.cont (by decide +kernel) (by decide +kernel)
private theorem cont24 : Continues (words 24) := rcSubsImm.cont (by decide +kernel) (by decide +kernel)
private theorem cont25 : Continues (words 25) := rcOrn.cont (by decide +kernel) (by decide +kernel)
private theorem cont26 : Continues (words 26) := rcAddShift.cont (by decide +kernel) (by decide +kernel)
private theorem cont27 : Continues (words 27) := rcCsel.cont (by decide +kernel) (by decide +kernel)
private theorem cont28 : Continues (words 28) := rcCsel.cont (by decide +kernel) (by decide +kernel)
private theorem cont29 : Continues (words 29) := continues_mem_of_decide (words 29) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont30 : Continues (words 30) := rcCsel.cont (by decide +kernel) (by decide +kernel)
private theorem cont31 : Continues (words 31) := rcCsel.cont (by decide +kernel) (by decide +kernel)
private theorem cont32 : Continues (words 32) := continues_mem_of_decide (words 32) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def f0  : MoveWide.Fields        := ⟨1#1, 0#2, 16705#16, 9#5⟩
private def f1  : LdpOffset.Fields       := ⟨1#1, 0#7, 10#5, 1#5, 8#5⟩
private def f2  : MoveWide.Fields        := ⟨1#1, 1#2, 53302#16, 9#5⟩
private def f3  : MoveWide.Fields        := ⟨1#1, 0#2, 41019#16, 12#5⟩
private def f4  : MoveWide.Fields        := ⟨1#1, 2#2, 24204#16, 9#5⟩
private def f5  : MoveWide.Fields        := ⟨1#1, 1#2, 44872#16, 12#5⟩
private def f6  : MoveWide.Fields        := ⟨1#1, 3#2, 49106#16, 9#5⟩
private def f7  : MoveWide.Fields        := ⟨1#1, 2#2, 56550#16, 12#5⟩
private def f8  : AddSubShift.Fields     := ⟨1#1, 0#2, 8#5, 0#6, 9#5, 9#5⟩
private def f9  : MoveWide.Fields        := ⟨1#1, 3#2, 47790#16, 12#5⟩
private def f10 : Orr.Fields             := ⟨1#1, 0#2, 8#5, 0#6, 10#5, 8#5⟩
private def f11 : AddSubCarry.Sbc.Fields := ⟨1#1, 31#5, 31#5, 11#5⟩
private def f12 : AddSubShift.Fields     := ⟨1#1, 0#2, 10#5, 0#6, 11#5, 13#5⟩
private def f13 : AddSubCarry.Sbc.Fields := ⟨1#1, 31#5, 11#5, 11#5⟩
private def f14 : AddSubShift.Fields     := ⟨1#1, 0#2, 12#5, 0#6, 13#5, 12#5⟩
private def f15 : Csinc.Fields           := ⟨1#1, 11#5, 3#4, 11#5, 11#5⟩
private def f16 : LdpOffset.Fields       := ⟨1#1, 2#7, 14#5, 1#5, 13#5⟩
private def f17 : MaskImmediate.Fields   := ⟨1#1, 1#1, 63#6, 63#6, 11#5, 11#5⟩
private def f18 : Orr.Fields             := ⟨1#1, 0#2, 14#5, 0#6, 13#5, 10#5⟩
private def f19 : AddSubShift.Fields     := ⟨1#1, 0#2, 13#5, 0#6, 11#5, 13#5⟩
private def f20 : Orr.Fields             := ⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩
private def f21 : AddSubCarry.Sbc.Fields := ⟨1#1, 31#5, 11#5, 10#5⟩
private def f22 : AddSubImm.Fields       := ⟨1#1, 11#5, 13#5, 2#12, 0#1⟩
private def f23 : Csinc.Fields           := ⟨1#1, 10#5, 3#4, 10#5, 10#5⟩
private def f24 : AddSubImm.Fields       := ⟨1#1, 31#5, 8#5, 0#12, 0#1⟩
private def f25 : Orn.Fields             := ⟨1#1, 0#2, 14#5, 0#6, 31#5, 8#5⟩
private def f26 : AddSubShift.Fields     := ⟨1#1, 2#2, 10#5, 63#6, 8#5, 8#5⟩
private def f27 : Csel.Fields            := ⟨1#1, 9#5, 0#4, 31#5, 9#5⟩
private def f28 : Csel.Fields            := ⟨1#1, 12#5, 0#4, 31#5, 12#5⟩
private def f29 : StpOffset.Fields       := ⟨1#1, 0#7, 12#5, 0#5, 9#5⟩
private def f30 : Csel.Fields            := ⟨1#1, 11#5, 0#4, 31#5, 9#5⟩
private def f31 : Csel.Fields            := ⟨1#1, 8#5, 0#4, 31#5, 8#5⟩
private def f32 : StpOffset.Fields       := ⟨1#1, 2#7, 8#5, 0#5, 9#5⟩

abbrev HalfOutput := Scalar.HalfOutput

/-! ## Step invariant -/

private def StepInv (E : Env) (g₀ : Vector (BitVec 64) 31) (sp₀ rPtr aPtr : BitVec 64)
    (a : Limbs4) : Nat → State → Prop
  | 0,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ FramePreserved g₀ sp₀ s
  | 1,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[9] = 0x0000000000004141#64 ∧ FramePreserved g₀ sp₀ s
  | 2,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x0000000000004141#64 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 3,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x00000000D0364141#64 ∧ s.regs.gpr[10] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 4,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x00000000D0364141#64 ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.gpr[12] = 0x000000000000A03B#64 ∧ FramePreserved g₀ sp₀ s
  | 5,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x00005E8CD0364141#64 ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.gpr[12] = 0x000000000000A03B#64 ∧ FramePreserved g₀ sp₀ s
  | 6,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = 0x00005E8CD0364141#64 ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.gpr[12] = 0x00000000AF48A03B#64 ∧ FramePreserved g₀ sp₀ s
  | 7,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = scN0 ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.gpr[12] = 0x00000000AF48A03B#64 ∧ FramePreserved g₀ sp₀ s
  | 8,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = scN0 ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.gpr[12] = 0x0000DCE6AF48A03B#64 ∧ FramePreserved g₀ sp₀ s
  | 9,  s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.gpr[12] = 0x0000DCE6AF48A03B#64 ∧ s.regs.PSTATE.C = subCarry64 scN0 a.d0 ∧ FramePreserved g₀ sp₀ s
  | 10, s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.gpr[12] = scN1 ∧ s.regs.PSTATE.C = subCarry64 scN0 a.d0 ∧ FramePreserved g₀ sp₀ s
  | 11, s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.gpr[12] = scN1 ∧ s.regs.PSTATE.C = subCarry64 scN0 a.d0 ∧ FramePreserved g₀ sp₀ s
  | 12, s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = a.d1 ∧ s.regs.gpr[11] = negFlag (nb0 a) ∧ s.regs.gpr[12] = scN1 ∧ FramePreserved g₀ sp₀ s
  | 13, s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[11] = negFlag (nb0 a) ∧ s.regs.gpr[12] = scN1 ∧ s.regs.gpr[13] = negFlag (nb0 a) - a.d1 ∧ s.regs.PSTATE.C = subCarry64 (negFlag (nb0 a)) a.d1 ∧ FramePreserved g₀ sp₀ s
  | 14, s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[11] = (if subCarry64 (negFlag (nb0 a)) a.d1 = 1#1 then negFlag (nb0 a) else negFlag (nb0 a) - 1#64) ∧ s.regs.gpr[12] = scN1 ∧ s.regs.gpr[13] = negFlag (nb0 a) - a.d1 ∧ FramePreserved g₀ sp₀ s
  | 15, s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[11] = (if subCarry64 (negFlag (nb0 a)) a.d1 = 1#1 then negFlag (nb0 a) else negFlag (nb0 a) - 1#64) ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.PSTATE.C = addCarry64 (negFlag (nb0 a) - a.d1) scN1 ∧ FramePreserved g₀ sp₀ s
  | 16, s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[11] = negFlag (nb1 a) ∧ s.regs.gpr[12] = nd1 a ∧ FramePreserved g₀ sp₀ s
  | 17, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[11] = negFlag (nb1 a) ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.gpr[13] = a.d2 ∧ s.regs.gpr[14] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 18, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[11] = negFlag (nb1 a) ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.gpr[13] = a.d2 ∧ s.regs.gpr[14] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 19, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = (a.d2 ||| a.d3) ∧ s.regs.gpr[11] = negFlag (nb1 a) ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.gpr[13] = a.d2 ∧ s.regs.gpr[14] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 20, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = (a.d1 ||| a.d0) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = (a.d2 ||| a.d3) ∧ s.regs.gpr[11] = negFlag (nb1 a) ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.gpr[13] = negFlag (nb1 a) - a.d2 ∧ s.regs.gpr[14] = a.d3 ∧ s.regs.PSTATE.C = subCarry64 (negFlag (nb1 a)) a.d2 ∧ FramePreserved g₀ sp₀ s
  | 21, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[11] = negFlag (nb1 a) ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.gpr[13] = negFlag (nb1 a) - a.d2 ∧ s.regs.gpr[14] = a.d3 ∧ s.regs.PSTATE.C = subCarry64 (negFlag (nb1 a)) a.d2 ∧ FramePreserved g₀ sp₀ s
  | 22, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = (if subCarry64 (negFlag (nb1 a)) a.d2 = 1#1 then negFlag (nb1 a) else negFlag (nb1 a) - 1#64) ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.gpr[13] = negFlag (nb1 a) - a.d2 ∧ s.regs.gpr[14] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 23, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = (if subCarry64 (negFlag (nb1 a)) a.d2 = 1#1 then negFlag (nb1 a) else negFlag (nb1 a) - 1#64) ∧ s.regs.gpr[11] = nd2 a ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.gpr[14] = a.d3 ∧ s.regs.PSTATE.C = subCarry64 (negFlag (nb1 a) - a.d2) 2#64 ∧ FramePreserved g₀ sp₀ s
  | 24, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = negFlag (nb2 a) ∧ s.regs.gpr[11] = nd2 a ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.gpr[14] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 25, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = negFlag (nb2 a) ∧ s.regs.gpr[11] = nd2 a ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.gpr[14] = a.d3 ∧ s.regs.PSTATE.Z = (if a.val = 0 then 1#1 else 0#1) ∧ FramePreserved g₀ sp₀ s
  | 26, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = ~~~a.d3 ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[10] = negFlag (nb2 a) ∧ s.regs.gpr[11] = nd2 a ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.PSTATE.Z = (if a.val = 0 then 1#1 else 0#1) ∧ FramePreserved g₀ sp₀ s
  | 27, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = nd3 a ∧ s.regs.gpr[9] = nd0 a ∧ s.regs.gpr[11] = nd2 a ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.PSTATE.Z = (if a.val = 0 then 1#1 else 0#1) ∧ FramePreserved g₀ sp₀ s
  | 28, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = nd3 a ∧ s.regs.gpr[9] = (if a.val = 0 then 0#64 else nd0 a) ∧ s.regs.gpr[11] = nd2 a ∧ s.regs.gpr[12] = nd1 a ∧ s.regs.PSTATE.Z = (if a.val = 0 then 1#1 else 0#1) ∧ FramePreserved g₀ sp₀ s
  | 29, s => HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = nd3 a ∧ s.regs.gpr[9] = (if a.val = 0 then 0#64 else nd0 a) ∧ s.regs.gpr[11] = nd2 a ∧ s.regs.gpr[12] = (if a.val = 0 then 0#64 else nd1 a) ∧ s.regs.PSTATE.Z = (if a.val = 0 then 1#1 else 0#1) ∧ FramePreserved g₀ sp₀ s
  | 30, s => LineCert.LdpView rPtr (if a.val = 0 then 0#64 else nd0 a) (if a.val = 0 then 0#64 else nd1 a) (seeReset s) ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = nd3 a ∧ s.regs.gpr[11] = nd2 a ∧ s.regs.PSTATE.Z = (if a.val = 0 then 1#1 else 0#1) ∧ FramePreserved g₀ sp₀ s
  | 31, s => LineCert.LdpView rPtr (if a.val = 0 then 0#64 else nd0 a) (if a.val = 0 then 0#64 else nd1 a) (seeReset s) ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = nd3 a ∧ s.regs.gpr[9] = (if a.val = 0 then 0#64 else nd2 a) ∧ s.regs.PSTATE.Z = (if a.val = 0 then 1#1 else 0#1) ∧ FramePreserved g₀ sp₀ s
  | 32, s => LineCert.LdpView rPtr (if a.val = 0 then 0#64 else nd0 a) (if a.val = 0 then 0#64 else nd1 a) (seeReset s) ∧ HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[8] = (if a.val = 0 then 0#64 else nd3 a) ∧ s.regs.gpr[9] = (if a.val = 0 then 0#64 else nd2 a) ∧ FramePreserved g₀ sp₀ s
  | _,  s => HasLimbs4 s rPtr (if a.val = 0 then Limbs4.zero else Limbs4.mk (nd0 a) (nd1 a) (nd2 a) (nd3 a)) ∧ FramePreserved g₀ sp₀ s

/-! ## Factored step lemmas (keeps kernel memory small) -/

private theorem step_0_15 (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr : BitVec 64) (a : Limbs4)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64)
    (i : Nat) (hi : i < 16) :
    Contract E (pcAt base i) (pcAt base (i + 1))
      (StepInv E g₀ sp₀ rPtr aPtr a i) (StepInv E g₀ sp₀ rPtr aPtr a (i + 1)) := by
  have hmem : E.code (pcAt base i) (words i) := hcode i (by change i < 34; omega)
  have hnext : E.code (pcAt base (i + 1)) (words (i + 1)) := hcode (i + 1) (by change i + 1 < 34; omega)
  match i with
  | 0 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movz cur.ready (regGuardOfCursor cur (by decide +kernel) cont0)
      f0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont0 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 0)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_Z f0 (gprVec (projRegs s)) = 0x0000000000004141#64 := by
      rw [f0, movz64_eq]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 1 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx9, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f1.Rn s.regs + LdpOffset.offset f1 = aPtr := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f1 = 0#64 by decide]; simp [f1, hx1]
    have hg : PairGuard s (words 1) f1 a.d0 a.d1 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
       by decide, by decide, by decide +kernel, avoids_of_continues cont1,
       cur.bt, by intro h; simp [f1] at h, hbase ▸ hL.1⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont1 res (by rw [res.pc, hpc]; exact pcAt_step base entry 1)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 8 a.d0).setIfInBounds 10 a.d1 := res.gpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' res.frame,
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))⟩
  | 2 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont2)
      f2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont2 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 2)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f2 (gprVec (projRegs s)) = 0x00000000D0364141#64 := by
      rw [f2, movk64_eq s 1#2 53302#16 9#5 (by decide) _ hx9]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 3 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movz cur.ready (regGuardOfCursor cur (by decide +kernel) cont3)
      f3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont3 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 3)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_Z f3 (gprVec (projRegs s)) = 0x000000000000A03B#64 := by
      rw [f3, movz64_eq]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 12 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 4 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hx12, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont4)
      f4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont4 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 4)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f4 (gprVec (projRegs s)) = 0x00005E8CD0364141#64 := by
      rw [f4, movk64_eq s 2#2 24204#16 9#5 (by decide) _ hx9]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 5 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hx12, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont5)
      f5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont5 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 5)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f5 (gprVec (projRegs s)) = 0x00000000AF48A03B#64 := by
      rw [f5, movk64_eq s 1#2 44872#16 12#5 (by decide) _ hx12]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 12 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 6 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hx12, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont6)
      f6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont6 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 6)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f6 (gprVec (projRegs s)) = scN0 := by
      rw [f6, movk64_eq s 3#2 49106#16 9#5 (by decide) _ hx9]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 7 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hx12, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont7)
      f7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont7 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 7)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f7 (gprVec (projRegs s)) = 0x0000DCE6AF48A03B#64 := by
      rw [f7, movk64_eq s 2#2 56550#16 12#5 (by decide) _ hx12]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 12 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 8 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hx12, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := subsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont8)
      f8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont8 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 8)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := subsShift64_val_cz s 9#5 8#5 9#5 (by decide) (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1
    rw [f8, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx9, hx8] at hgpr
    have hC : t.regs.PSTATE.C = subCarry64 scN0 a.d0 := by
      rw [res.out.2.2.1.2.2.1, f8, hfl.2.1]; simp only [BitVec.toNat_ofNat]; rw [hx9, hx8]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)]; rfl,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 9 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hx12, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := movk cur.ready (regGuardOfCursor cur (by decide +kernel) cont9)
      f9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont9 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 9)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : moveWideG .MoveWideOp_K f9 (gprVec (projRegs s)) = scN1 := by
      rw [f9, movk64_eq s 3#2 47790#16 12#5 (by decide) _ hx12]; decide +kernel
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 12 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [res.out.2.2.1.2.2.1, userNZCV_C s cur.ready.el]; exact hC,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 10 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hx12, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := orr cur.ready (regGuardOfCursor cur (by decide +kernel) cont10)
      f10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont10 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 10)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : orrValue s f10 = a.d1 ||| a.d0 := by
      rw [f10, orrX_val s 8#5 10#5 8#5 (by decide) (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hx10, hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [res.out.2.2.1.2.2.1, userNZCV_C s cur.ready.el]; exact hC,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 11 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hx12, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := sbc cur.ready (regGuardOfCursor cur (by decide +kernel) cont11)
      f11 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont11 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 11)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (carryResult true (AddSubCarry.Sbc.operands f11) (projRegs s)).1 = negFlag (nb0 a) := by
      rw [f11, sbc64_xzr_xzr s cur.ready.el 11#5, hC]
      unfold subCarry64 nb0 negFlag
      by_cases hgt : a.d0.toNat > scN0.toNat
      · have hle : ¬ (a.d0.toNat ≤ scN0.toNat) := by omega
        simp [hgt, hle]
      · have hle : a.d0.toNat ≤ scN0.toNat := by omega
        simp [hgt, hle]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 11 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 12 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx10, hx11, hx12, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := subsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont12)
      f12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont12 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 12)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := subsShift64_val_cz s 11#5 10#5 13#5 (by decide) (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 13 _ := res.out.2.1
    rw [f12, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx11, hx10] at hgpr
    have hC : t.regs.PSTATE.C = subCarry64 (negFlag (nb0 a)) a.d1 := by
      rw [res.out.2.2.1.2.2.1, f12, hfl.2.1]; simp only [BitVec.toNat_ofNat]; rw [hx11, hx10]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_eq (by decide)],
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 13 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx11, hx12, hx13, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := sbc cur.ready (regGuardOfCursor cur (by decide +kernel) cont13)
      f13 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont13 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 13)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (carryResult true (AddSubCarry.Sbc.operands f13) (projRegs s)).1 =
        (if subCarry64 (negFlag (nb0 a)) a.d1 = 1#1 then negFlag (nb0 a) else negFlag (nb0 a) - 1#64) := by
      rw [f13, sbc64_xn_xzr s cur.ready.el 11#5 11#5 (by decide), hC]; simp only [BitVec.toNat_ofNat]; rw [hx11]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 11 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx13],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 14 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx11, hx12, hx13, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont14)
      f14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont14 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 14)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := addsShift64_val_c s 13#5 12#5 12#5 (by decide) (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 12 _ := res.out.2.1
    rw [f14, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx13, hx12] at hgpr
    have hC : t.regs.PSTATE.C = addCarry64 (negFlag (nb0 a) - a.d1) scN1 := by
      rw [res.out.2.2.1.2.2.1, f14, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx13, hx12]
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_eq (by decide)]; rfl,
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 15 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx11, hx12, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csinc cur.ready (regGuardOfCursor cur (by decide +kernel) cont15)
      f15 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont15 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 15)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : selectU true false (Csinc.operands f15) (projRegs s) = negFlag (nb1 a) := by
      rw [f15, csinc_hs_val s cur.ready.el 11#5 11#5 (by decide), hC]
      simp only [BitVec.toNat_ofNat]; rw [hx11]
      exact borrowPropStep a.d1 scN1 (nb0 a)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 11 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx1],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | i + 16 => exact absurd hi (by omega)

private theorem step_16_28 (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr : BitVec 64) (a : Limbs4)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64)
    (i : Nat) (hlo : 16 ≤ i) (hi : i < 29) :
    Contract E (pcAt base i) (pcAt base (i + 1))
      (StepInv E g₀ sp₀ rPtr aPtr a i) (StepInv E g₀ sp₀ rPtr aPtr a (i + 1)) := by
  have hmem : E.code (pcAt base i) (words i) := hcode i (by change i < 34; omega)
  have hnext : E.code (pcAt base (i + 1)) (words (i + 1)) := hcode (i + 1) (by change i + 1 < 34; omega)
  match i with
  | 16 =>
    intro s hAt ⟨hL, hW, hx0, hx1, hx8, hx9, hx11, hx12, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f16.Rn s.regs + LdpOffset.offset f16 = aPtr + 16#64 := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f16 = 16#64 by decide]; simp [f16, hx1]
    have hg : PairGuard s (words 16) f16 a.d2 a.d3 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
       by decide, by decide, by decide +kernel, avoids_of_continues cont16,
       cur.bt, by intro h; simp [f16] at h, hbase ▸ hL.2⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont16 res (by rw [res.pc, hpc]; exact pcAt_step base entry 16)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 13 a.d2).setIfInBounds 14 a.d3 := res.gpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_eq (by decide)],
      framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))⟩
  | 17 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx11, hx12, hx13, hx14, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hm17 : (Bitfield.masks f17).isSome = true := by decide +kernel
    obtain ⟨t, _, _, res⟩ := sbfm cur.ready (regGuardOfCursor cur (by decide +kernel) cont17)
      f17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm17
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont17 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 17)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : bitfieldG true true f17 ((Bitfield.masks f17).get hm17).1 ((Bitfield.masks f17).get hm17).2 (gprVec (projRegs s)) = negFlag (nb1 a) :=
      sbfm63_negFlag s 11#5 11#5 (by decide) hm17 (nb1 a) hx11
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 11 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx13],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx14],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 18 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx11, hx12, hx13, hx14, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := orr cur.ready (regGuardOfCursor cur (by decide +kernel) cont18)
      f18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont18 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 18)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : orrValue s f18 = a.d2 ||| a.d3 := by
      rw [f18, orrX_val s 14#5 13#5 10#5 (by decide) (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hx13, hx14]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx13],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx14],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 19 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := subsShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont19)
      f19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont19 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 19)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := subsShift64_val_cz s 11#5 13#5 13#5 (by decide) (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 13 _ := res.out.2.1
    rw [f19, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx11, hx13] at hgpr
    have hC : t.regs.PSTATE.C = subCarry64 (negFlag (nb1 a)) a.d2 := by
      rw [res.out.2.2.1.2.2.1, f19, hfl.2.1]; simp only [BitVec.toNat_ofNat]; rw [hx11, hx13]
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx14],
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 20 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := orr cur.ready (regGuardOfCursor cur (by decide +kernel) cont20)
      f20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont20 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 20)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : orrValue s f20 = (a.d1 ||| a.d0) ||| (a.d2 ||| a.d3) := by
      rw [f20, orrX_val s 10#5 8#5 8#5 (by decide) (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hx8, hx10]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx13],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx14],
      by rw [res.out.2.2.1.2.2.1, userNZCV_C s cur.ready.el]; exact hC,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 21 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx11, hx12, hx13, hx14, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := sbc cur.ready (regGuardOfCursor cur (by decide +kernel) cont21)
      f21 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont21 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 21)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (carryResult true (AddSubCarry.Sbc.operands f21) (projRegs s)).1 =
        (if subCarry64 (negFlag (nb1 a)) a.d2 = 1#1 then negFlag (nb1 a) else negFlag (nb1 a) - 1#64) := by
      rw [f21, sbc64_xn_xzr s cur.ready.el 11#5 10#5 (by decide), hC]; simp only [BitVec.toNat_ofNat]; rw [hx11]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx13],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx14],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 22 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx10, hx12, hx13, hx14, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := subsImm cur.ready (regGuardOfCursor cur (by decide +kernel) cont22)
      f22 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont22 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 22)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hfl := subsImm64_val_c s 11#5 13#5 2#12 (by decide)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 11 _ := res.out.2.1
    rw [f22, hfl.1] at hgpr; simp only [BitVec.toNat_ofNat] at hgpr; rw [hx13] at hgpr
    have hC : t.regs.PSTATE.C = subCarry64 (negFlag (nb1 a) - a.d2) 2#64 := by
      rw [res.out.2.2.1.2.2.1, f22, hfl.2]; simp only [BitVec.toNat_ofNat]; rw [hx13]; rfl
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_eq (by decide)]; rfl,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx14],
      hC, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 23 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx10, hx11, hx12, hx14, hC, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csinc cur.ready (regGuardOfCursor cur (by decide +kernel) cont23)
      f23 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont23 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 23)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : selectU true false (Csinc.operands f23) (projRegs s) = negFlag (nb2 a) := by
      rw [f23, csinc_hs_val s cur.ready.el 10#5 10#5 (by decide), hC]
      simp only [BitVec.toNat_ofNat]; rw [hx10]
      exact borrowPropStep2 a.d2 (nb1 a)
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx14],
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 24 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx10, hx11, hx12, hx14, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := subsImm cur.ready (regGuardOfCursor cur (by decide +kernel) cont24)
      f24 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont24 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 24)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hZ : t.regs.PSTATE.Z = (if a.val = 0 then 1#1 else 0#1) := by
      rw [res.out.2.2.1.2.1, f24, subsImm0_z s 8#5 31#5 (by decide)]
      change (if s.regs.gpr[8] = 0#64 then 1#1 else 0#1) = _
      rw [hx8]
      by_cases h0 : a.val = 0
      · simp [h0, (or4_zero_iff a).mpr h0]
      · have hne : ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) ≠ 0#64 := fun h => h0 ((or4_zero_iff a).mp h)
        simp [h0, hne]
    have hg : t.regs.gpr = s.regs.gpr.setIfInBounds 31 _ := res.out.2.1
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hg, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hg, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hg, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hg, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hg, gpr_set_ne (by decide) (by decide), hx12],
      by rw [hg, gpr_set_ne (by decide) (by decide), hx14],
      hZ, framePreserved_set hFr res.out.2.2.2.1 hg (Or.inr rfl)⟩
  | 25 =>
    intro s hAt ⟨hW, hx0, hx9, hx10, hx11, hx12, hx14, hZ, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := orn cur.ready (regGuardOfCursor cur (by decide +kernel) cont25)
      f25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont25 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 25)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : logicalValue .LogicalOp_ORR true (Orn.operands f25) s = ~~~a.d3 := by
      rw [f25, orn64_xzr_val s 14#5 8#5 (by decide)]; simp only [BitVec.toNat_ofNat]; rw [hx14]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx10],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [res.out.2.2.1.2.1, userNZCV_Z s cur.ready.el]; exact hZ,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 26 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx10, hx11, hx12, hZ, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := addShift cur.ready (regGuardOfCursor cur (by decide +kernel) cont26)
      f26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont26 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 26)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : (AddSubShift.result false false f26 (onGpr (gprVec (projRegs s)))).1 = nd3 a := by
      rw [f26, addShift_asr63_val s 8#5 10#5 8#5 (by decide) (by decide)]
      simp only [BitVec.toNat_ofNat]; rw [hx8, hx10, sshift63_negFlag]; rfl
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [res.out.2.2.1.2.1, userNZCV_Z s cur.ready.el]; exact hZ,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 27 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx11, hx12, hZ, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csel cur.ready (regGuardOfCursor cur (by decide +kernel) cont27)
      f27 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont27 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 27)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : selectU false false (Csel.operands f27) (projRegs s) = (if a.val = 0 then 0#64 else nd0 a) := by
      rw [f27, csel_eq_xzr_val s cur.ready.el 9#5 9#5 (by decide), hZ]
      simp only [BitVec.toNat_ofNat]; rw [hx9]; by_cases h0 : a.val = 0 <;> simp [h0]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx12],
      by rw [res.out.2.2.1.2.1, userNZCV_Z s cur.ready.el]; exact hZ,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | 28 =>
    intro s hAt ⟨hW, hx0, hx8, hx9, hx11, hx12, hZ, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨t, _, _, res⟩ := csel cur.ready (regGuardOfCursor cur (by decide +kernel) cont28)
      f28 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont28 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 28)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hv : selectU false false (Csel.operands f28) (projRegs s) = (if a.val = 0 then 0#64 else nd1 a) := by
      rw [f28, csel_eq_xzr_val s cur.ready.el 12#5 12#5 (by decide), hZ]
      simp only [BitVec.toNat_ofNat]; rw [hx12]; by_cases h0 : a.val = 0 <;> simp [h0]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 12 _ := res.out.2.1; rw [hv] at hgpr
    exact ⟨1, t, run, hAt', halfOutput_carry hW run,
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
      by rw [hgpr, gpr_set_ne (by decide) (by decide), hx11],
      by rw [hgpr, gpr_set_eq (by decide)],
      by rw [res.out.2.2.1.2.1, userNZCV_Z s cur.ready.el]; exact hZ,
      framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
  | i + 29 => exact absurd hi (by omega)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => exact absurd hlo (by omega)


private theorem hnr29 : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words 29) = true := by decide +kernel
private theorem hcf29 : classifyForm (words 29) = some StpOffset.form := by decide +kernel
private theorem henc29 : StpOffset.encode f29 = words 29 := by decide +kernel
private theorem hov29 : StpOffset.ovST f29 = false := by decide +kernel
private theorem hnr32 : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words 32) = true := by decide +kernel
private theorem hcf32 : classifyForm (words 32) = some StpOffset.form := by decide +kernel
private theorem henc32 : StpOffset.encode f32 = words 32 := by decide +kernel
private theorem hov32 : StpOffset.ovST f32 = false := by decide +kernel

private theorem step_29_aux (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr v0 v1 v8 v11 : BitVec 64) (z : BitVec 1) (hlow : rPtr.toNat + 32 ≤ 2^55)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64)
    (s : State) (hAt : At E (pcAt base 29) s)
    (hW : HalfOutput E s rPtr) (hx0 : s.regs.gpr[0] = rPtr)
    (hx8 : s.regs.gpr[8] = v8) (hx9 : s.regs.gpr[9] = v0)
    (hx11 : s.regs.gpr[11] = v11) (hx12 : s.regs.gpr[12] = v1)
    (hZ : s.regs.PSTATE.Z = z) (hFr : FramePreserved g₀ sp₀ s) :
    ∃ n t, Run E n s t ∧ At E (pcAt base (29 + 1)) t ∧
      LineCert.LdpView rPtr v0 v1 (seeReset t) ∧ HalfOutput E t rPtr ∧
      t.regs.gpr[0] = rPtr ∧ t.regs.gpr[8] = v8 ∧ t.regs.gpr[11] = v11 ∧
      t.regs.PSTATE.Z = z ∧ FramePreserved g₀ sp₀ t := by
  have hmem : E.code (pcAt base 29) (words 29) := hcode 29 (by decide)
  have hnext : E.code (pcAt base (29 + 1)) (words (29 + 1)) := hcode (29 + 1) (by decide)
  obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
  have hva : pairVa f29 s = rPtr := by
    unfold pairVa; rw [baseVal_gpr (by decide), show StpOffset.offset f29 = 0#64 by decide]; simp [f29, hx0]
  have hg : WriteHalfGuard s (words 29) f29.Rn (pairVa f29 s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva]
    exact ⟨hnr29,avoids_of_continues cont29,cur.bt,cur.small,cur.sep,hW.1.alias,
      by intro h; simp [f29] at h, hW.1.wr,hW.2.2.1,hW.2.2.2.2.1,hW.1.low⟩
  obtain ⟨t, _, _, post, hfl⟩ := stpOffHalfF cur.ready f29 hcf29 henc29 rfl hov29 hg
  have hd9 : IsaWitness.Forms.Impl.LdstKit.storeData 64 f29.Rt s.regs = v0 := by
    simp [IsaWitness.Forms.Impl.LdstKit.storeData, f29, hx9]
  have hd12 : IsaWitness.Forms.Impl.LdstKit.storeData 64 f29.Rt2 s.regs = v1 := by
    simp [IsaWitness.Forms.Impl.LdstKit.storeData, f29, hx12]
  rw [hva, hd9, hd12] at post
  obtain ⟨run, hAt'⟩ := stepPairStore good hmem hnext hpc cur cont29 post (by rw [post.pc, hpc]; exact pcAt_step base entry 29) hW.2.2.2.2.2.2.1
  obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
  exact ⟨1, t, run, hAt',
    ldpView_of_pairPost run cur' post hW.2.2.1 (by omega),
    halfOutput_carry hW run,
    by rw [post.gpr]; exact hx0,
    by rw [post.gpr]; exact hx8,
    by rw [post.gpr]; exact hx11,
    by rw [hfl.2.1]; exact hZ,
    ⟨post.sp.trans hFr.1, fun r' hr' h19 => by rw [post.gpr]; exact hFr.2 r' hr' h19⟩⟩

private theorem step_29 (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr : BitVec 64) (a : Limbs4) (hlow : rPtr.toNat + 32 ≤ 2^55)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 29) (pcAt base (29 + 1))
      (StepInv E g₀ sp₀ rPtr aPtr a 29) (StepInv E g₀ sp₀ rPtr aPtr a (29 + 1)) := by
  intro s hAt ⟨hW, hx0, hx8, hx9, hx11, hx12, hZ, hFr⟩
  exact step_29_aux E good hdet base hcode rPtr
    (if a.val = 0 then 0#64 else nd0 a) (if a.val = 0 then 0#64 else nd1 a)
    (nd3 a) (nd2 a) (if a.val = 0 then 1#1 else 0#1) hlow g₀ sp₀
    s hAt hW hx0 hx8 hx9 hx11 hx12 hZ hFr

private theorem step_30 (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr : BitVec 64) (a : Limbs4)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 30) (pcAt base (30 + 1))
      (StepInv E g₀ sp₀ rPtr aPtr a 30) (StepInv E g₀ sp₀ rPtr aPtr a (30 + 1)) := by
  have hmem : E.code (pcAt base 30) (words 30) := hcode 30 (by decide)
  have hnext : E.code (pcAt base (30 + 1)) (words (30 + 1)) := hcode (30 + 1) (by decide)
  intro s hAt ⟨hLo, hW, hx0, hx8, hx11, hZ, hFr⟩
  obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
  obtain ⟨t, _, _, res⟩ := csel cur.ready (regGuardOfCursor cur (by decide +kernel) cont30)
    f30 (by decide +kernel) (by decide +kernel)
  obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont30 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 30)
  obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
  have hv : selectU false false (Csel.operands f30) (projRegs s) = (if a.val = 0 then 0#64 else nd2 a) := by
    rw [f30, csel_eq_xzr_val s cur.ready.el 11#5 9#5 (by decide), hZ]
    simp only [BitVec.toNat_ofNat]; rw [hx11]; by_cases h0 : a.val = 0 <;> simp [h0]
  have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 _ := res.out.2.1; rw [hv] at hgpr
  exact ⟨1, t, run, hAt', ldpView_of_noWrite hLo run cur' (fun q _ => res.frame q),
    halfOutput_carry hW run,
    by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
    by rw [hgpr, gpr_set_ne (by decide) (by decide), hx8],
    by rw [hgpr, gpr_set_eq (by decide)],
    by rw [res.out.2.2.1.2.1, userNZCV_Z s cur.ready.el]; exact hZ,
    framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩

private theorem step_31 (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr : BitVec 64) (a : Limbs4)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 31) (pcAt base (31 + 1))
      (StepInv E g₀ sp₀ rPtr aPtr a 31) (StepInv E g₀ sp₀ rPtr aPtr a (31 + 1)) := by
  have hmem : E.code (pcAt base 31) (words 31) := hcode 31 (by decide)
  have hnext : E.code (pcAt base (31 + 1)) (words (31 + 1)) := hcode (31 + 1) (by decide)
  intro s hAt ⟨hLo, hW, hx0, hx8, hx9, hZ, hFr⟩
  obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
  obtain ⟨t, _, _, res⟩ := csel cur.ready (regGuardOfCursor cur (by decide +kernel) cont31)
    f31 (by decide +kernel) (by decide +kernel)
  obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont31 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 31)
  obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
  have hv : selectU false false (Csel.operands f31) (projRegs s) = (if a.val = 0 then 0#64 else nd3 a) := by
    rw [f31, csel_eq_xzr_val s cur.ready.el 8#5 8#5 (by decide), hZ]
    simp only [BitVec.toNat_ofNat]; rw [hx8]; by_cases h0 : a.val = 0 <;> simp [h0]
  have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 _ := res.out.2.1; rw [hv] at hgpr
  exact ⟨1, t, run, hAt', ldpView_of_noWrite hLo run cur' (fun q _ => res.frame q),
    halfOutput_carry hW run,
    by rw [hgpr, gpr_set_ne (by decide) (by decide), hx0],
    by rw [hgpr, gpr_set_eq (by decide)],
    by rw [hgpr, gpr_set_ne (by decide) (by decide), hx9],
    framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩

private theorem step_32_aux (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr v0 v1 v2 v3 : BitVec 64) (hlow : rPtr.toNat + 32 ≤ 2^55)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64)
    (s : State) (hAt : At E (pcAt base 32) s)
    (hLo : LineCert.LdpView rPtr v0 v1 (seeReset s))
    (hW : HalfOutput E s rPtr) (hx0 : s.regs.gpr[0] = rPtr)
    (hx8 : s.regs.gpr[8] = v3) (hx9 : s.regs.gpr[9] = v2)
    (hFr : FramePreserved g₀ sp₀ s) :
    ∃ n t, Run E n s t ∧ At E (pcAt base (32 + 1)) t ∧
      HasLimbs4 t rPtr (Limbs4.mk v0 v1 v2 v3) ∧ FramePreserved g₀ sp₀ t := by
  have hmem : E.code (pcAt base 32) (words 32) := hcode 32 (by decide)
  have hnext : E.code (pcAt base (32 + 1)) (words (32 + 1)) := hcode (32 + 1) (by decide)
  obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
  have hva : pairVa f32 s = rPtr + 16#64 := by
    unfold pairVa; rw [baseVal_gpr (by decide), show StpOffset.offset f32 = 16#64 by decide]; simp [f32, hx0]
  have hg : WriteHalfGuard s (words 32) f32.Rn (pairVa f32 s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva]
    exact ⟨hnr32,avoids_of_continues cont32,cur.bt,cur.small,cur.sep,hW.2.1.alias,
      by intro h; simp [f32] at h, hW.2.1.wr,hW.2.2.2.1,hW.2.2.2.2.2.1,hW.2.1.low⟩
  obtain ⟨t, _, _, post, _⟩ := stpOffHalfF cur.ready f32 hcf32 henc32 rfl hov32 hg
  have hd9 : IsaWitness.Forms.Impl.LdstKit.storeData 64 f32.Rt s.regs = v2 := by
    simp [IsaWitness.Forms.Impl.LdstKit.storeData, f32, hx9]
  have hd8 : IsaWitness.Forms.Impl.LdstKit.storeData 64 f32.Rt2 s.regs = v3 := by
    simp [IsaWitness.Forms.Impl.LdstKit.storeData, f32, hx8]
  rw [hva, hd9, hd8] at post
  obtain ⟨run, hAt'⟩ := stepPairStore good hmem hnext hpc cur cont32 post (by rw [post.pc, hpc]; exact pcAt_step base entry 32) hW.2.2.2.2.2.2.2
  obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
  have hlow16 : (rPtr + 16#64).toNat + 16 ≤ 2^55 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨1, t, run, hAt',
    ⟨ldpView_of_pairPost_disj hLo run cur' post (limbs4_halves_disj hlow),
     ldpView_of_pairPost run cur' post hW.2.2.2.1 hlow16⟩,
    ⟨post.sp.trans hFr.1, fun r' hr' h19 => by rw [post.gpr]; exact hFr.2 r' hr' h19⟩⟩

private theorem step_32 (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr : BitVec 64) (a : Limbs4) (hlow : rPtr.toNat + 32 ≤ 2^55)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 32) (pcAt base (32 + 1))
      (StepInv E g₀ sp₀ rPtr aPtr a 32) (StepInv E g₀ sp₀ rPtr aPtr a (32 + 1)) := by
  intro s hAt ⟨hLo, hW, hx0, hx8, hx9, hFr⟩
  have hres_eq : (if a.val = 0 then Limbs4.zero else Limbs4.mk (nd0 a) (nd1 a) (nd2 a) (nd3 a)) =
      Limbs4.mk (if a.val = 0 then 0#64 else nd0 a) (if a.val = 0 then 0#64 else nd1 a)
                (if a.val = 0 then 0#64 else nd2 a) (if a.val = 0 then 0#64 else nd3 a) := by
    by_cases h0 : a.val = 0 <;> simp [h0, Limbs4.zero]
  obtain ⟨n, t, run, hAt', hL, hFr'⟩ := step_32_aux E good hdet base hcode rPtr
    (if a.val = 0 then 0#64 else nd0 a) (if a.val = 0 then 0#64 else nd1 a)
    (if a.val = 0 then 0#64 else nd2 a) (if a.val = 0 then 0#64 else nd3 a)
    hlow g₀ sp₀ s hAt hLo hW hx0 hx8 hx9 hFr
  rw [← hres_eq] at hL
  exact ⟨n, t, run, hAt', hL, hFr'⟩

/-! ## Main joined contract for `ct_sc_neg` (aliasing-safe, `rPtr` may equal `aPtr`) -/

theorem ct_sc_neg_half (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr : BitVec 64) (a : Limbs4) (ha : a.val < scN)
    (hlow : rPtr.toNat + 32 ≤ 2^55)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => HasLimbs4 s aPtr a ∧ HalfOutput E s rPtr ∧
        s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ FramePreserved g₀ sp₀ s)
      (fun s => HasLimbs4 s rPtr (scNeg a) ∧ FramePreserved g₀ sp₀ s) := by
  have hwalk := walk_run E base (StepInv E g₀ sp₀ rPtr aPtr a) ?_
  · intro s hAt hPre
    obtain ⟨n, t, run, hAt', hPost, hFr⟩ := hwalk s hAt hPre
    rw [negLimbs_eq_scNeg ha] at hPost
    exact ⟨n, t, run, hAt', hPost, hFr⟩
  intro i hi
  by_cases h1 : i < 16
  · exact step_0_15 E good hdet base hcode rPtr aPtr a g₀ sp₀ i h1
  · by_cases h2 : i < 29
    · exact step_16_28 E good hdet base hcode rPtr aPtr a g₀ sp₀ i (by omega) h2
    · match i with
      | 29 => exact step_29 E good hdet base hcode rPtr aPtr a hlow g₀ sp₀
      | 30 => exact step_30 E good hdet base hcode rPtr aPtr a g₀ sp₀
      | 31 => exact step_31 E good hdet base hcode rPtr aPtr a g₀ sp₀
      | 32 => exact step_32 E good hdet base hcode rPtr aPtr a hlow g₀ sp₀
      | i + 33 => exact absurd hi (by change ¬ (i + 33 + 1 < 34); omega)
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => exact absurd h2 (by omega)

theorem ct_sc_neg_contract (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr : BitVec 64) (a : Limbs4) (ha : a.val < scN)
    (hlow : rPtr.toNat + 32 ≤ 2^55)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => HasLimbs4 s aPtr a ∧ WritableLimbs4 E s rPtr ∧
        s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ FramePreserved g₀ sp₀ s)
      (fun s => HasLimbs4 s rPtr (scNeg a) ∧ FramePreserved g₀ sp₀ s) := by
  refine Contract.conseq ?_ (ct_sc_neg_half E good hdet base hcode rPtr aPtr a ha hlow g₀ sp₀) (fun _ h => h)
  rintro s ⟨read,w,rest⟩
  exact ⟨read,w.half,rest⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScNeg
end
