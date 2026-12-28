/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.ToBytesMem
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesBlocks

/-! Relate the shifted registers to the big-endian byte view. -/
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
set_option maxHeartbeats 900000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (t : Limbs4)


theorem frame30 (r : Nat) (hr : r < 31) (ok : r ≤ 1 ∨ 19 ≤ r) :
    (b0_g_30 base g sp fl V t.d0 t.d1 t.d2 t.d3)[r] = g[r] := by
  simp (disch := omega) [b0_g_30,b0_g_29,b0_g_28,b0_g_27,b0_g_26,b0_g_25,b0_g_24,b0_g_23,
    b0_g_22,b0_g_21,b0_g_20,b0_g_19,b0_g_18,b0_g_17,b0_g_16,b0_g_15,
    b0_g_14,b0_g_13,b0_g_12,b0_g_11,b0_g_10,b0_g_9,b0_g_8,b0_g_7,
    b0_g_6,b0_g_5,b0_g_4,b0_g_3,b0_g_2,b0_g_1,Conditional.Csel.operands,Conditional.Csinc.operands]

theorem top :
    (b0_g_30 base g sp fl V t.d0 t.d1 t.d2 t.d3)[14] = (scCondSubN t).1.d3 := by
  simp (disch := decide) [b0_g_30,b0_g_29,Conditional.Csel.operands,select3]

theorem upper :
    (b0_g_30 base g sp fl V t.d0 t.d1 t.d2 t.d3)[12] = (scCondSubN t).1.d2 := by
  simp (disch := decide) [b0_g_30,Conditional.Csel.operands,select2]

theorem keep36 (r : Nat) (hr : r < 31) (ne : r ≠ 8) :
    (b0_g_36 base g sp fl V t.d0 t.d1 t.d2 t.d3)[r] =
    (b0_g_35 base g sp fl V t.d0 t.d1 t.d2 t.d3)[r] := by
  simp (disch := omega) [b0_g_36,Conditional.Csel.operands]

theorem extract (x : BitVec 64) (i : Nat) :
    (x >>> i).extractLsb' 0 8 = BitVec.ofNat 8 (x.toNat / 2 ^ i) := by
  unfold BitVec.extractLsb'
  rw [Nat.shiftRight_zero,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem setHere {r s : Nat} {v : Vector (BitVec 64) 31} {x : BitVec 64}
    (h : r < 31) (eq : r = s) : (v.setIfInBounds s x)[r]'h = x := by
  subst s
  simp

theorem rightAt {n : Nat} (x : MaskImmediate.Fields) (wm tm : BitVec n)
    (size : n = 64) (lr : x.Rn.toNat < 31)
    (mask : tm.setWidth 64 = IsaWitness.Release.Export.KitL1.lowMask64 (64 - x.immr.toNat))
    (part : wm.setWidth 64 &&& tm.setWidth 64 = tm.setWidth 64) :
    IsaWitness.Release.Export.KitL1.bitfieldG false true x wm tm g = g[x.Rn.toNat] >>> x.immr.toNat := by
  subst n
  simp only [BitVec.setWidth_eq] at mask part
  exact right g x wm tm lr mask part

/-- Infer the offset list from the generated stores. The finite check proves
coverage even when bytes from different limbs are interleaved. -/
theorem placed :
    b0_V_91 base g sp fl V t.d0 t.d1 t.d2 t.d3 = patchBytes32 V g[0] (scToBytes t) := by
  simp only [b0_V_91,b0_V_90,b0_V_89,b0_V_88,b0_V_87,b0_V_86,b0_V_85,b0_V_84,
    b0_V_83,b0_V_81,b0_V_79,b0_V_77,b0_V_75,b0_V_73,b0_V_71,b0_V_69,
    b0_V_67,b0_V_65,b0_V_63,b0_V_61,b0_V_59,b0_V_56,b0_V_54,b0_V_52,
    b0_V_51,b0_V_49,b0_V_47,b0_V_44,b0_V_42,b0_V_40,b0_V_37,b0_V_34]
  apply finish
  · iterate 32 apply emit
    exact start
    all_goals try (apply Nat.lt_of_succ_le; decide)
    all_goals
      simp (disch := decide +kernel) only [b0_g_82,b0_g_80,b0_g_78,b0_g_76,b0_g_74,b0_g_72,b0_g_70,b0_g_68,
        b0_g_66,b0_g_64,b0_g_62,b0_g_60,b0_g_58,b0_g_57,b0_g_55,b0_g_53,
        b0_g_50,b0_g_48,b0_g_46,b0_g_45,b0_g_43,b0_g_41,b0_g_39,b0_g_38,
        b0_g_35,b0_g_33,b0_g_32,b0_g_31,gpr_set_ne,setHere,keep36,frame30]
    all_goals
      try simp (disch := decide +kernel) only [rightAt,gpr_set_ne,keep36]
    all_goals
      simp (disch := decide) [b0_g_35,b0_g_33,b0_g_32,b0_g_31,top,upper,select0,select1,scToBytes,be64Byte,extract]
      <;> try simp [BitVec.extractLsb']
  · decide +kernel

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
end
