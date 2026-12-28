/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesBlocks

/-! Projection of the first two candidate limbs and the carry into limb two. -/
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


theorem keepWide (v : Vector (BitVec 64) 31) (hw : BitVec 2) (imm : BitVec 16)
    (rd : BitVec 5) (lt : rd.toNat < 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_K ⟨1#1,hw,imm,rd⟩ v =
      MoveWide.moveResult .MoveWideOp_K hw imm v[rd.toNat] := movkG_eq v hw imm rd lt _ rfl

theorem inputs :
    let v := b0_g_8 base g sp fl V t.d0 t.d1 t.d2 t.d3
    v[8] = t.d0 ∧ v[9] = scC0 ∧ v[10] = t.d1 ∧
      v[12] = 0x231950B75FC5#64 := by
  simp (disch := decide) [b0_g_8,b0_g_7,b0_g_6,b0_g_5,b0_g_4,b0_g_3,b0_g_2,b0_g_1,
    keepWide,movzG_eq]
  <;> decide +kernel

theorem lowLimb :
    let v := b0_g_10 base g sp fl V t.d0 t.d1 t.d2 t.d3
    let f := b0_fl_9 base g sp fl V t.d0 t.d1 t.d2 t.d3
    v[9] = csU0 t ∧ v[12] = scC1 + 1#64 ∧
      Sail.BitVec.extractLsb f 1 1 = (if csB0 t then 1#1 else 0#1) := by
  obtain ⟨a,b,d,e⟩ := inputs base g sp fl V t
  have step := addsShiftG_val_c (b0_g_8 base g sp fl V t.d0 t.d1 t.d2 t.d3)
    8#5 9#5 9#5 (by decide) (by decide)
  simp only [BitVec.toNat_ofNat] at step
  rw [a,b] at step
  refine ⟨?_,?_,?_⟩
  · simp (disch := decide) [b0_g_10,b0_g_9,step.1,csU0]
  · simp (disch := decide) [b0_g_10,b0_g_9,keepWide,e]
    <;> decide +kernel
  · exact step.2.trans (by simp [csB0,addCarry64])

theorem nextInput :
    let v := b0_g_12 base g sp fl V t.d0 t.d1 t.d2 t.d3
    v[10] = t.d1 ∧ v[11] = carryFlag (csB0 t) ∧ v[12] = scC1 + 1#64 := by
  obtain ⟨_,k,c⟩ := lowLimb base g sp fl V t
  have h := (inputs base g sp fl V t).2.2.1
  have x : (b0_g_11 base g sp fl V t.d0 t.d1 t.d2 t.d3)[11] = carryFlag (csB0 t) := by
    rw [b0_g_11]
    refine (gpr_set_eq (by decide)).trans ((sbcG_xzr_xzr _ _ 11#5).trans ?_)
    rw [c]
    cases csB0 t <;> decide
  refine ⟨?_,?_,?_⟩
  · simp (disch := decide) [b0_g_12,b0_g_11,b0_g_10,b0_g_9,h]
  · rw [b0_g_12]
    exact (gpr_set_eq (by decide)).trans
      (sbfm63G_carryFlag _ 11#5 11#5 (by decide) _ _ x)
  · simp (disch := decide) [b0_g_12,b0_g_11,k]

theorem limbOne :
    let v := b0_g_16 base g sp fl V t.d0 t.d1 t.d2 t.d3
    v[11] = csU1 t ∧ v[12] = carryFlag (csB1 t) := by
  obtain ⟨d,x,k⟩ := nextInput base g sp fl V t
  have a := addsShiftG_val_c (b0_g_12 base g sp fl V t.d0 t.d1 t.d2 t.d3)
    10#5 11#5 13#5 (by decide) (by decide)
  simp only [BitVec.toNat_ofNat] at a
  rw [d,x] at a
  have sum : (b0_g_14 base g sp fl V t.d0 t.d1 t.d2 t.d3)[13] = t.d1 + carryFlag (csB0 t) := by
    simp (disch := decide) [b0_g_14,b0_g_13,Conditional.Csinc.operands,a.1]
  have c : (b0_g_14 base g sp fl V t.d0 t.d1 t.d2 t.d3)[14] =
      if addCarry64 t.d1 (carryFlag (csB0 t)) = 1#1 then carryFlag (csB0 t) + 1#64
      else carryFlag (csB0 t) := by
    rw [b0_g_14]
    refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 11#5 14#5 (by decide)).trans ?_)
    erw [b0_fl_13,a.2]
    simp (disch := decide) [b0_g_13,x]
  have b := addsShiftG_val_c (b0_g_14 base g sp fl V t.d0 t.d1 t.d2 t.d3)
    13#5 12#5 11#5 (by decide) (by decide)
  have offset : (b0_g_14 base g sp fl V t.d0 t.d1 t.d2 t.d3)[12] = scC1 + 1#64 := by
    simp (disch := decide) [b0_g_14,b0_g_13,Conditional.Csinc.operands,k]
  simp only [BitVec.toNat_ofNat] at b
  rw [sum,offset] at b
  constructor
  · simp (disch := decide) [b0_g_16,b0_g_15,b.1,csU1]
  · rw [b0_g_16]
    refine (gpr_set_eq (by decide)).trans ((sbcG_xn_xzr _ _ 14#5 12#5 (by decide)).trans ?_)
    erw [b0_fl_15,b.2]
    simp (disch := decide) [b0_g_15,c]
    exact carryPropStep t.d1 scC1 (by decide +kernel) (csB0 t)

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
end
