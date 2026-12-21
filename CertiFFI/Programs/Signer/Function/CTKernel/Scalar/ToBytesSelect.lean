/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.ToBytesHigh
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesBlocks

/-! The four selected words are the canonical scalar in register order. -/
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


theorem select3 :
    (b0_g_28 base g sp fl V t.d0 t.d1 t.d2 t.d3)[14] = (scCondSubN t).1.d3 := by
  have hn := (limb3 base g sp fl V t).2
  have orig : (b0_g_27 base g sp fl V t.d0 t.d1 t.d2 t.d3)[14] = t.d3 := by
    simp (disch := decide) [b0_g_27,b0_g_26,b0_g_25,b0_g_24,b0_g_23,b0_g_22,b0_g_21,
      b0_g_20,b0_g_19,b0_g_18,b0_g_17,Conditional.Csinc.operands]
  have cand : (b0_g_27 base g sp fl V t.d0 t.d1 t.d2 t.d3)[16] = csU3 t := by
    have h := (limb3 base g sp fl V t).1
    simp (disch := decide) [b0_g_27,h]
  rw [← csRes_eq_scCondSubN,b0_g_28]
  refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 14#5 16#5 14#5
    (by decide) (by decide)).trans ?_)
  simp only [BitVec.toNat_ofNat]
  rw [hn,orig,cand]
  unfold csRes
  cases csB3 t <;> rfl

theorem select2 :
    (b0_g_29 base g sp fl V t.d0 t.d1 t.d2 t.d3)[12] = (scCondSubN t).1.d2 := by
  have hn := (limb3 base g sp fl V t).2
  have orig : (b0_g_28 base g sp fl V t.d0 t.d1 t.d2 t.d3)[13] = t.d2 := by
    simp (disch := decide) [b0_g_28,b0_g_27,b0_g_26,b0_g_25,b0_g_24,b0_g_23,b0_g_22,
      b0_g_21,b0_g_20,b0_g_19,b0_g_18,b0_g_17,Conditional.Csinc.operands,Conditional.Csel.operands]
  have cand : (b0_g_28 base g sp fl V t.d0 t.d1 t.d2 t.d3)[15] = csU2 t := by
    have h := (limb2 base g sp fl V t).1
    simp (disch := decide) [b0_g_28,b0_g_27,b0_g_26,b0_g_25,b0_g_24,b0_g_23,b0_g_22,Conditional.Csinc.operands,Conditional.Csel.operands,h]
  rw [← csRes_eq_scCondSubN,b0_g_29]
  refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 13#5 15#5 12#5
    (by decide) (by decide)).trans ?_)
  simp only [BitVec.toNat_ofNat]
  rw [hn,orig,cand]
  unfold csRes
  cases csB3 t <;> rfl

theorem select1 :
    (b0_g_30 base g sp fl V t.d0 t.d1 t.d2 t.d3)[10] = (scCondSubN t).1.d1 := by
  have hn := (limb3 base g sp fl V t).2
  have orig : (b0_g_29 base g sp fl V t.d0 t.d1 t.d2 t.d3)[10] = t.d1 := by
    simp (disch := decide) [b0_g_29,b0_g_28,b0_g_27,b0_g_26,b0_g_25,b0_g_24,b0_g_23,
      b0_g_22,b0_g_21,b0_g_20,b0_g_19,b0_g_18,b0_g_17,b0_g_16,
      b0_g_15,b0_g_14,b0_g_13,b0_g_12,b0_g_11,b0_g_10,b0_g_9,
      b0_g_8,b0_g_7,b0_g_6,b0_g_5,b0_g_4,b0_g_3,b0_g_2,Conditional.Csinc.operands,Conditional.Csel.operands]
  have cand : (b0_g_29 base g sp fl V t.d0 t.d1 t.d2 t.d3)[11] = csU1 t := by
    have h := (limbOne base g sp fl V t).1
    simp (disch := decide) [b0_g_29,b0_g_28,b0_g_27,b0_g_26,b0_g_25,b0_g_24,b0_g_23,
      b0_g_22,b0_g_21,b0_g_20,b0_g_19,b0_g_18,b0_g_17,Conditional.Csinc.operands,Conditional.Csel.operands,h]
  rw [← csRes_eq_scCondSubN,b0_g_30]
  refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 10#5 11#5 10#5
    (by decide) (by decide)).trans ?_)
  simp only [BitVec.toNat_ofNat]
  rw [hn,orig,cand]
  unfold csRes
  cases csB3 t <;> rfl

theorem select0 :
    (b0_g_36 base g sp fl V t.d0 t.d1 t.d2 t.d3)[8] = (scCondSubN t).1.d0 := by
  have hn := (limb3 base g sp fl V t).2
  have orig : (b0_g_35 base g sp fl V t.d0 t.d1 t.d2 t.d3)[8] = t.d0 := by
    simp (disch := decide) [b0_g_35,b0_g_33,b0_g_32,b0_g_31,b0_g_30,b0_g_29,b0_g_28,
      b0_g_27,b0_g_26,b0_g_25,b0_g_24,b0_g_23,b0_g_22,b0_g_21,
      b0_g_20,b0_g_19,b0_g_18,b0_g_17,b0_g_16,b0_g_15,b0_g_14,
      b0_g_13,b0_g_12,b0_g_11,b0_g_10,b0_g_9,b0_g_8,b0_g_7,
      b0_g_6,b0_g_5,b0_g_4,b0_g_3,b0_g_2,Conditional.Csinc.operands,Conditional.Csel.operands]
  have cand : (b0_g_35 base g sp fl V t.d0 t.d1 t.d2 t.d3)[9] = csU0 t := by
    have h := (lowLimb base g sp fl V t).1
    simp (disch := decide) [b0_g_35,b0_g_33,b0_g_32,b0_g_31,b0_g_30,b0_g_29,b0_g_28,
      b0_g_27,b0_g_26,b0_g_25,b0_g_24,b0_g_23,b0_g_22,b0_g_21,
      b0_g_20,b0_g_19,b0_g_18,b0_g_17,b0_g_16,b0_g_15,b0_g_14,
      b0_g_13,b0_g_12,b0_g_11,Conditional.Csinc.operands,Conditional.Csel.operands,h]
  rw [← csRes_eq_scCondSubN,b0_g_36]
  refine (gpr_set_eq (by decide)).trans ((cselG_mi_val _ _ _ _ 8#5 9#5 8#5
    (by decide) (by decide)).trans ?_)
  simp only [BitVec.toNat_ofNat]
  rw [hn,orig,cand]
  unfold csRes
  cases csB3 t <;> rfl

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
end
