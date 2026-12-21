/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.ToBytesLow
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesBlocks

/-! High limbs and the final selection flag. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
open CertiFFI.Math.Limbs4 Scalar.Math SimStep CondSubN SnapEval
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Card.Rules.Release.Export
open Gen.CtScToBytesBlocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (t : Limbs4)


theorem limb2 :
    let v := b0_g_21 base g sp fl V t.d0 t.d1 t.d2 t.d3
    v[15] = csU2 t ∧
      (b0_g_22 base g sp fl V t.d0 t.d1 t.d2 t.d3)[12] = carryFlag (csB2 t) := by
  have prev := (limbOne base g sp fl V t).2
  have x : (b0_g_18 base g sp fl V t.d0 t.d1 t.d2 t.d3)[12] = carryFlag (csB1 t) := by
    rw [b0_g_18]
    refine (gpr_set_eq (by decide)).trans
      (sbfm63G_carryFlag _ 12#5 12#5 (by decide) _ _ ?_)
    simp (disch := decide) [b0_g_17,prev]
  have d : (b0_g_18 base g sp fl V t.d0 t.d1 t.d2 t.d3)[13] = t.d2 := by
    simp (disch := decide) [b0_g_18,b0_g_17]
  have a := addsShiftG_val_c (b0_g_18 base g sp fl V t.d0 t.d1 t.d2 t.d3) 13#5 12#5 15#5 (by decide) (by decide)
  simp only [BitVec.toNat_ofNat] at a
  rw [d,x] at a
  have sum : (b0_g_20 base g sp fl V t.d0 t.d1 t.d2 t.d3)[15] = t.d2 + carryFlag (csB1 t) := by
    simp (disch := decide) [b0_g_20,b0_g_19,Conditional.Csinc.operands,a.1]
  have c : (b0_g_20 base g sp fl V t.d0 t.d1 t.d2 t.d3)[12] =
      if addCarry64 t.d2 (carryFlag (csB1 t)) = 1#1 then carryFlag (csB1 t) + 1#64
      else carryFlag (csB1 t) := by
    rw [b0_g_20]
    refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 12#5 12#5 (by decide)).trans ?_)
    erw [b0_fl_19,a.2]
    simp (disch := decide) [b0_g_19,x]
  have step := addsImmG_val_c (pcAt base 20) (b0_g_20 base g sp fl V t.d0 t.d1 t.d2 t.d3) sp 0#4 15#5 15#5 2#12 (by decide)
  simp only [BitVec.toNat_ofNat] at step
  rw [sum] at step
  constructor
  · rw [b0_g_21]
    exact (gpr_set_eq (by decide)).trans step.1
  · rw [b0_g_22]
    refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 12#5 12#5 (by decide)).trans ?_)
    erw [b0_fl_21,step.2]
    simp (disch := decide) [b0_g_21,c]
    exact carryPropStep t.d2 scC2 (by decide +kernel) (csB1 t)

theorem limb3 :
    let v := b0_g_26 base g sp fl V t.d0 t.d1 t.d2 t.d3
    v[16] = csU3 t ∧
      Sail.BitVec.extractLsb (b0_fl_27 base g sp fl V t.d0 t.d1 t.d2 t.d3) 3 3 = (if csB3 t then 0#1 else 1#1) := by
  have prev := (limb2 base g sp fl V t).2
  have x : (b0_g_23 base g sp fl V t.d0 t.d1 t.d2 t.d3)[12] = carryFlag (csB2 t) := by
    rw [b0_g_23]
    refine (gpr_set_eq (by decide)).trans
      (sbfm63G_carryFlag _ 12#5 12#5 (by decide) _ _ ?_)
    exact prev
  have d : (b0_g_23 base g sp fl V t.d0 t.d1 t.d2 t.d3)[14] = t.d3 := by
    simp (disch := decide) [b0_g_23,b0_g_22,b0_g_21,b0_g_20,b0_g_19,b0_g_18,b0_g_17,Conditional.Csinc.operands]
  have a := addsShiftG_val_c (b0_g_23 base g sp fl V t.d0 t.d1 t.d2 t.d3) 14#5 12#5 16#5 (by decide) (by decide)
  simp only [BitVec.toNat_ofNat] at a
  rw [d,x] at a
  have sum : (b0_g_25 base g sp fl V t.d0 t.d1 t.d2 t.d3)[16] = t.d3 + carryFlag (csB2 t) := by
    simp (disch := decide) [b0_g_25,b0_g_24,Conditional.Csinc.operands,a.1]
  have c : (b0_g_25 base g sp fl V t.d0 t.d1 t.d2 t.d3)[12] =
      if addCarry64 t.d3 (carryFlag (csB2 t)) = 1#1 then carryFlag (csB2 t) + 1#64
      else carryFlag (csB2 t) := by
    rw [b0_g_25]
    refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 12#5 12#5 (by decide)).trans ?_)
    erw [b0_fl_24,a.2]
    simp (disch := decide) [b0_g_24,x]
  have step := addsImmG_val_c (pcAt base 25) (b0_g_25 base g sp fl V t.d0 t.d1 t.d2 t.d3) sp 0#4 16#5 16#5 1#12 (by decide)
  simp only [BitVec.toNat_ofNat] at step
  rw [sum] at step
  constructor
  · rw [b0_g_26]
    exact (gpr_set_eq (by decide)).trans step.1
  · rw [b0_fl_27]
    refine (sbcsG_xn_xzr_n_flag _ _ 12#5 31#5 (by decide) (csB3 t) ?_).2
    erw [b0_fl_26,step.2]
    simp (disch := decide) [b0_g_26,c]
    exact carryPropStep t.d3 0#64 (by decide +kernel) (csB2 t)

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
end
