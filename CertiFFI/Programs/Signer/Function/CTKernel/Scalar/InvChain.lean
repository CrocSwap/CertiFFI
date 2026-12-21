/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvSetup

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScInvBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul (Disjoint64 patchLimbs4 patchStack48 ct_sc_mul_ret_contract)
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScSqrN
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open SvebM1b
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
variable {E : Env} {s : State} {p base mul sq : W} {U : Bytes} {g₀ : Regs} {x : Nat}

theorem chain1 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 15) (pcAt base 43)
      (Live s p U g₀ x [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0])
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step1 : Contract E (pcAt base 15) (pcAt base 19)
      (Live s p U g₀ x [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0])
      (Live s p U g₀ x [0, 0, 2, 1, 3, 0, 0, 0, 0, 0, 0]) := by
    refine Contract.seq (prepare h20 (fun g V => block1 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 1) (d := 4) (a := 3) (b := 2) (ks := [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block1_out b1_g_18 b1_g_17 b1_g_16
    rw [addSP, addSP, add20, h, BitVec.add_assoc]
    rfl
  have step2 : Contract E (pcAt base 19) (pcAt base 23)
      (Live s p U g₀ x [0, 0, 2, 1, 3, 0, 0, 0, 0, 0, 0])
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 0, 0, 0, 0, 0]) := by
    refine Contract.seq (prepare h20 (fun g V => block2 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 2) (d := 5) (a := 4) (b := 2) (ks := [0, 0, 2, 1, 3, 0, 0, 0, 0, 0, 0])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block2_out b2_g_22 b2_g_21 b2_g_20
    rw [addSP, add20, h, BitVec.add_assoc, add20, gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc]
    rfl
  have step3 : Contract E (pcAt base 23) (pcAt base 27)
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 0, 0, 0, 0, 0])
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 0, 0, 0, 0]) := by
    refine Contract.seq (prepare h20 (fun g V => block3 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 3) (d := 6) (a := 5) (b := 2) (ks := [0, 0, 2, 1, 3, 5, 0, 0, 0, 0, 0])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block3_out b3_g_26 b3_g_25 b3_g_24
    rw [addSP, add20, h, BitVec.add_assoc, add20, gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc]
    rfl
  have step4 : Contract E (pcAt base 27) (pcAt base 31)
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 0, 0, 0, 0])
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 0, 0, 0]) := by
    refine Contract.seq (prepare h20 (fun g V => block4 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 4) (d := 7) (a := 6) (b := 2) (ks := [0, 0, 2, 1, 3, 5, 7, 0, 0, 0, 0])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block4_out b4_g_30 b4_g_29 b4_g_28
    rw [addSP, add20, h, BitVec.add_assoc, add20, gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc]
    rfl
  have step5 : Contract E (pcAt base 31) (pcAt base 35)
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 0, 0, 0])
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 11, 0, 0]) := by
    refine Contract.seq (prepare h20 (fun g V => block5 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 5) (d := 8) (a := 7) (b := 2) (ks := [0, 0, 2, 1, 3, 5, 7, 9, 0, 0, 0])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block5_out b5_g_34 b5_g_33 b5_g_32
    rw [addSP, add20, h, BitVec.add_assoc, add20, gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc]
    rfl
  have step6 : Contract E (pcAt base 35) (pcAt base 39)
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 11, 0, 0])
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 11, 13, 0]) := by
    refine Contract.seq (prepare h20 (fun g V => block6 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 6) (d := 9) (a := 8) (b := 2) (ks := [0, 0, 2, 1, 3, 5, 7, 9, 11, 0, 0])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block6_out b6_g_38 b6_g_37 b6_g_36
    rw [addSP, add20, h, BitVec.add_assoc, add20, gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc]
    rfl
  have step7 : Contract E (pcAt base 39) (pcAt base 43)
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 11, 13, 0])
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block7 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 7) (d := 10) (a := 9) (b := 2) (ks := [0, 0, 2, 1, 3, 5, 7, 9, 11, 13, 0])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block7_out b7_g_42 b7_g_41 b7_g_40
    rw [addSP, add20, h, BitVec.add_assoc, add20, gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc]
    rfl
  exact Contract.seq step1 (Contract.seq step2 (Contract.seq step3 (Contract.seq step4 (Contract.seq step5 (Contract.seq step6 step7)))))

theorem chain8 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 43) (pcAt base 75)
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [16320, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step8 : Contract E (pcAt base 43) (pcAt base 47)
      (Live s p U g₀ x [0, 0, 2, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [0, 0, 6, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block8 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 8) (d := 2) (a := 4) (n := 1) (ks := [0, 0, 2, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block8_out b8_g_46 b8_g_45 b8_g_44
    rw [mov32, add20, gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP]
    rfl
  have step9 : Contract E (pcAt base 47) (pcAt base 51)
      (Live s p U g₀ x [0, 0, 6, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [0, 0, 7, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block9 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 9) (d := 2) (a := 2) (b := 3) (ks := [0, 0, 6, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block9_out b9_g_50 b9_g_49 b9_g_48
    rw [addSP, addSP, addSP]
    rfl
  have step10 : Contract E (pcAt base 51) (pcAt base 55)
      (Live s p U g₀ x [0, 0, 7, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [0, 56, 7, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block10 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 10) (d := 1) (a := 2) (n := 3) (ks := [0, 0, 7, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block10_out b10_g_54 b10_g_53 b10_g_52
    rw [mov32, addSP, addSP]
    rfl
  have step11 : Contract E (pcAt base 55) (pcAt base 59)
      (Live s p U g₀ x [0, 56, 7, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [0, 63, 7, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block11 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 11) (d := 1) (a := 1) (b := 2) (ks := [0, 56, 7, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block11_out b11_g_58 b11_g_57 b11_g_56
    rw [addSP, addSP, addSP]
    rfl
  have step12 : Contract E (pcAt base 59) (pcAt base 63)
      (Live s p U g₀ x [0, 63, 7, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [0, 63, 252, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block12 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 12) (d := 2) (a := 1) (n := 2) (ks := [0, 63, 7, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block12_out b12_g_62 b12_g_61 b12_g_60
    rw [mov32, addSP, addSP]
    rfl
  have step13 : Contract E (pcAt base 63) (pcAt base 67)
      (Live s p U g₀ x [0, 63, 252, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [0, 63, 255, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block13 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 13) (d := 2) (a := 2) (b := 4) (ks := [0, 63, 252, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block13_out b13_g_66 b13_g_65 b13_g_64
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step14 : Contract E (pcAt base 67) (pcAt base 71)
      (Live s p U g₀ x [0, 63, 255, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [16320, 63, 255, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block14 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 14) (d := 0) (a := 2) (n := 6) (ks := [0, 63, 255, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block14_out b14_g_70 b14_g_69 b14_g_68
    rw [mov32, addSP, addSP]
    rfl
  have step15 : Contract E (pcAt base 71) (pcAt base 75)
      (Live s p U g₀ x [16320, 63, 255, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [16320, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block15 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 15) (d := 1) (a := 0) (b := 1) (ks := [16320, 63, 255, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block15_out b15_g_74 b15_g_73 b15_g_72
    rw [addSP, addSP, addSP]
    rfl
  exact Contract.seq step8 (Contract.seq step9 (Contract.seq step10 (Contract.seq step11 (Contract.seq step12 (Contract.seq step13 (Contract.seq step14 step15))))))

theorem chain16 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 75) (pcAt base 107)
      (Live s p U g₀ x [16320, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 85070591730234615865843651857942052863, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step16 : Contract E (pcAt base 75) (pcAt base 79)
      (Live s p U g₀ x [16320, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [268419072, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block16 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 16) (d := 0) (a := 1) (n := 14) (ks := [16320, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block16_out b16_g_78 b16_g_77 b16_g_76
    rw [mov32, addSP, addSP]
    rfl
  have step17 : Contract E (pcAt base 79) (pcAt base 83)
      (Live s p U g₀ x [268419072, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [268435455, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block17 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 17) (d := 0) (a := 0) (b := 1) (ks := [268419072, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block17_out b17_g_82 b17_g_81 b17_g_80
    rw [addSP, addSP, addSP]
    rfl
  have step18 : Contract E (pcAt base 83) (pcAt base 87)
      (Live s p U g₀ x [268435455, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [268435455, 16383, 72057593769492480, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block18 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 18) (d := 2) (a := 0) (n := 28) (ks := [268435455, 16383, 255, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block18_out b18_g_86 b18_g_85 b18_g_84
    rw [mov32, addSP, addSP]
    rfl
  have step19 : Contract E (pcAt base 87) (pcAt base 91)
      (Live s p U g₀ x [268435455, 16383, 72057593769492480, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [268435455, 16383, 72057594037927935, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block19 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 19) (d := 2) (a := 2) (b := 0) (ks := [268435455, 16383, 72057593769492480, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block19_out b19_g_90 b19_g_89 b19_g_88
    rw [addSP, addSP, addSP]
    rfl
  have step20 : Contract E (pcAt base 91) (pcAt base 95)
      (Live s p U g₀ x [268435455, 16383, 72057594037927935, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827556472902291292160, 16383, 72057594037927935, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block20 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 20) (d := 0) (a := 2) (n := 56) (ks := [268435455, 16383, 72057594037927935, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block20_out b20_g_94 b20_g_93 b20_g_92
    rw [mov32, addSP, addSP]
    rfl
  have step21 : Contract E (pcAt base 95) (pcAt base 99)
      (Live s p U g₀ x [5192296858534827556472902291292160, 16383, 72057594037927935, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 72057594037927935, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block21 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 21) (d := 0) (a := 0) (b := 2) (ks := [5192296858534827556472902291292160, 16383, 72057594037927935, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block21_out b21_g_98 b21_g_97 b21_g_96
    rw [addSP, addSP, addSP]
    rfl
  have step22 : Contract E (pcAt base 99) (pcAt base 103)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 72057594037927935, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 85070591730234615865843651857942036480, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block22 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 22) (d := 2) (a := 0) (n := 14) (ks := [5192296858534827628530496329220095, 16383, 72057594037927935, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block22_out b22_g_102 b22_g_101 b22_g_100
    rw [mov32, addSP, addSP]
    rfl
  have step23 : Contract E (pcAt base 103) (pcAt base 107)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 85070591730234615865843651857942036480, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 85070591730234615865843651857942052863, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block23 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 23) (d := 2) (a := 2) (b := 1) (ks := [5192296858534827628530496329220095, 16383, 85070591730234615865843651857942036480, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block23_out b23_g_106 b23_g_105 b23_g_104
    rw [addSP, addSP, addSP]
    rfl
  exact Contract.seq step16 (Contract.seq step17 (Contract.seq step18 (Contract.seq step19 (Contract.seq step20 (Contract.seq step21 (Contract.seq step22 step23))))))

theorem chain24 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 107) (pcAt base 139)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 85070591730234615865843651857942052863, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 696898287454081973172991196020261297059285, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step24 : Contract E (pcAt base 107) (pcAt base 111)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 85070591730234615865843651857942052863, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 170141183460469231731687303715884105726, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block24 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 24) (d := 2) (a := 2) (n := 1) (ks := [5192296858534827628530496329220095, 16383, 85070591730234615865843651857942052863, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block24_out b24_g_110 b24_g_109 b24_g_108
    rw [mov32, addSP, addSP]
    rfl
  have step25 : Contract E (pcAt base 111) (pcAt base 115)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 170141183460469231731687303715884105726, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 170141183460469231731687303715884105727, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block25 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 25) (d := 2) (a := 2) (b := 3) (ks := [5192296858534827628530496329220095, 16383, 170141183460469231731687303715884105726, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block25_out b25_g_114 b25_g_113 b25_g_112
    rw [addSP, addSP, addSP]
    rfl
  have step26 : Contract E (pcAt base 115) (pcAt base 119)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 170141183460469231731687303715884105727, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 5444517870735015415413993718908291383264, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block26 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 26) (d := 2) (a := 2) (n := 5) (ks := [5192296858534827628530496329220095, 16383, 170141183460469231731687303715884105727, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block26_out b26_g_118 b26_g_117 b26_g_116
    rw [mov32, addSP, addSP]
    rfl
  have step27 : Contract E (pcAt base 119) (pcAt base 123)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 5444517870735015415413993718908291383264, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 5444517870735015415413993718908291383275, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block27 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 27) (d := 2) (a := 2) (b := 8) (ks := [5192296858534827628530496329220095, 16383, 5444517870735015415413993718908291383264, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block27_out b27_g_122 b27_g_121 b27_g_120
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step28 : Contract E (pcAt base 123) (pcAt base 127)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 5444517870735015415413993718908291383275, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 43556142965880123323311949751266331066200, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block28 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 28) (d := 2) (a := 2) (n := 3) (ks := [5192296858534827628530496329220095, 16383, 5444517870735015415413993718908291383275, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block28_out b28_g_126 b28_g_125 b28_g_124
    rw [mov32, addSP, addSP]
    rfl
  have step29 : Contract E (pcAt base 127) (pcAt base 131)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 43556142965880123323311949751266331066200, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 43556142965880123323311949751266331066205, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block29 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 29) (d := 2) (a := 2) (b := 5) (ks := [5192296858534827628530496329220095, 16383, 43556142965880123323311949751266331066200, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block29_out b29_g_130 b29_g_129 b29_g_128
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step30 : Contract E (pcAt base 131) (pcAt base 135)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 43556142965880123323311949751266331066205, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 696898287454081973172991196020261297059280, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block30 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 30) (d := 2) (a := 2) (n := 4) (ks := [5192296858534827628530496329220095, 16383, 43556142965880123323311949751266331066205, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block30_out b30_g_134 b30_g_133 b30_g_132
    rw [mov32, addSP, addSP]
    rfl
  have step31 : Contract E (pcAt base 135) (pcAt base 139)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 696898287454081973172991196020261297059280, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 696898287454081973172991196020261297059285, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block31 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 31) (d := 2) (a := 2) (b := 5) (ks := [5192296858534827628530496329220095, 16383, 696898287454081973172991196020261297059280, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block31_out b31_g_138 b31_g_137 b31_g_136
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  exact Contract.seq step24 (Contract.seq step25 (Contract.seq step26 (Contract.seq step27 (Contract.seq step28 (Contract.seq step29 (Contract.seq step30 step31))))))

theorem chain32 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 139) (pcAt base 171)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 696898287454081973172991196020261297059285, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 45671926166590716193865151022383844364077332199, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step32 : Contract E (pcAt base 139) (pcAt base 143)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 696898287454081973172991196020261297059285, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11150372599265311570767859136324180752948560, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block32 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 32) (d := 2) (a := 2) (n := 4) (ks := [5192296858534827628530496329220095, 16383, 696898287454081973172991196020261297059285, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block32_out b32_g_142 b32_g_141 b32_g_140
    rw [mov32, addSP, addSP]
    rfl
  have step33 : Contract E (pcAt base 143) (pcAt base 147)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11150372599265311570767859136324180752948560, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11150372599265311570767859136324180752948567, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block33 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 33) (d := 2) (a := 2) (b := 6) (ks := [5192296858534827628530496329220095, 16383, 11150372599265311570767859136324180752948560, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block33_out b33_g_146 b33_g_145 b33_g_144
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step34 : Contract E (pcAt base 147) (pcAt base 151)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11150372599265311570767859136324180752948567, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 356811923176489970264571492362373784094354144, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block34 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 34) (d := 2) (a := 2) (n := 5) (ks := [5192296858534827628530496329220095, 16383, 11150372599265311570767859136324180752948567, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block34_out b34_g_150 b34_g_149 b34_g_148
    rw [mov32, addSP, addSP]
    rfl
  have step35 : Contract E (pcAt base 151) (pcAt base 155)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 356811923176489970264571492362373784094354144, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 356811923176489970264571492362373784094354157, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block35 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 35) (d := 2) (a := 2) (b := 9) (ks := [5192296858534827628530496329220095, 16383, 356811923176489970264571492362373784094354144, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block35_out b35_g_154 b35_g_153 b35_g_152
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step36 : Contract E (pcAt base 155) (pcAt base 159)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 356811923176489970264571492362373784094354157, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 1427247692705959881058285969449495136377416628, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block36 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 36) (d := 2) (a := 2) (n := 2) (ks := [5192296858534827628530496329220095, 16383, 356811923176489970264571492362373784094354157, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block36_out b36_g_158 b36_g_157 b36_g_156
    rw [mov32, addSP, addSP]
    rfl
  have step37 : Contract E (pcAt base 159) (pcAt base 163)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 1427247692705959881058285969449495136377416628, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 1427247692705959881058285969449495136377416631, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block37 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 37) (d := 2) (a := 2) (b := 4) (ks := [5192296858534827628530496329220095, 16383, 1427247692705959881058285969449495136377416628, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block37_out b37_g_162 b37_g_161 b37_g_160
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step38 : Contract E (pcAt base 163) (pcAt base 167)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 1427247692705959881058285969449495136377416631, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 45671926166590716193865151022383844364077332192, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block38 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 38) (d := 2) (a := 2) (n := 5) (ks := [5192296858534827628530496329220095, 16383, 1427247692705959881058285969449495136377416631, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block38_out b38_g_166 b38_g_165 b38_g_164
    rw [mov32, addSP, addSP]
    rfl
  have step39 : Contract E (pcAt base 167) (pcAt base 171)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 45671926166590716193865151022383844364077332192, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 45671926166590716193865151022383844364077332199, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block39 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 39) (d := 2) (a := 2) (b := 6) (ks := [5192296858534827628530496329220095, 16383, 45671926166590716193865151022383844364077332192, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block39_out b39_g_170 b39_g_169 b39_g_168
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  exact Contract.seq step32 (Contract.seq step33 (Contract.seq step34 (Contract.seq step35 (Contract.seq step36 (Contract.seq step37 (Contract.seq step38 step39))))))

theorem chain40 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 171) (pcAt base 203)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 45671926166590716193865151022383844364077332199, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11972621413014756705924586149611790496976688172029417, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step40 : Contract E (pcAt base 171) (pcAt base 175)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 45671926166590716193865151022383844364077332199, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 2923003274661805836407369665432566039300949260736, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block40 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 40) (d := 2) (a := 2) (n := 6) (ks := [5192296858534827628530496329220095, 16383, 45671926166590716193865151022383844364077332199, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block40_out b40_g_174 b40_g_173 b40_g_172
    rw [mov32, addSP, addSP]
    rfl
  have step41 : Contract E (pcAt base 175) (pcAt base 179)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 2923003274661805836407369665432566039300949260736, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 2923003274661805836407369665432566039300949260749, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block41 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 41) (d := 2) (a := 2) (b := 9) (ks := [5192296858534827628530496329220095, 16383, 2923003274661805836407369665432566039300949260736, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block41_out b41_g_178 b41_g_177 b41_g_176
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step42 : Contract E (pcAt base 179) (pcAt base 183)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 2923003274661805836407369665432566039300949260749, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 93536104789177786765035829293842113257630376343968, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block42 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 42) (d := 2) (a := 2) (n := 5) (ks := [5192296858534827628530496329220095, 16383, 2923003274661805836407369665432566039300949260749, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block42_out b42_g_182 b42_g_181 b42_g_180
    rw [mov32, addSP, addSP]
    rfl
  have step43 : Contract E (pcAt base 183) (pcAt base 187)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 93536104789177786765035829293842113257630376343968, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 93536104789177786765035829293842113257630376343979, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block43 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 43) (d := 2) (a := 2) (b := 8) (ks := [5192296858534827628530496329220095, 16383, 93536104789177786765035829293842113257630376343968, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block43_out b43_g_186 b43_g_185 b43_g_184
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step44 : Contract E (pcAt base 187) (pcAt base 191)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 93536104789177786765035829293842113257630376343979, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 1496577676626844588240573268701473812122086021503664, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block44 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 44) (d := 2) (a := 2) (n := 4) (ks := [5192296858534827628530496329220095, 16383, 93536104789177786765035829293842113257630376343979, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block44_out b44_g_190 b44_g_189 b44_g_188
    rw [mov32, addSP, addSP]
    rfl
  have step45 : Contract E (pcAt base 191) (pcAt base 195)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 1496577676626844588240573268701473812122086021503664, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 1496577676626844588240573268701473812122086021503677, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block45 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 45) (d := 2) (a := 2) (b := 9) (ks := [5192296858534827628530496329220095, 16383, 1496577676626844588240573268701473812122086021503664, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block45_out b45_g_194 b45_g_193 b45_g_192
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step46 : Contract E (pcAt base 195) (pcAt base 199)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 1496577676626844588240573268701473812122086021503677, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11972621413014756705924586149611790496976688172029416, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block46 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 46) (d := 2) (a := 2) (n := 3) (ks := [5192296858534827628530496329220095, 16383, 1496577676626844588240573268701473812122086021503677, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block46_out b46_g_198 b46_g_197 b46_g_196
    rw [mov32, addSP, addSP]
    rfl
  have step47 : Contract E (pcAt base 199) (pcAt base 203)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11972621413014756705924586149611790496976688172029416, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11972621413014756705924586149611790496976688172029417, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block47 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 47) (d := 2) (a := 2) (b := 3) (ks := [5192296858534827628530496329220095, 16383, 11972621413014756705924586149611790496976688172029416, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block47_out b47_g_202 b47_g_201 b47_g_200
    rw [addSP, addSP, addSP]
    rfl
  exact Contract.seq step40 (Contract.seq step41 (Contract.seq step42 (Contract.seq step43 (Contract.seq step44 (Contract.seq step45 (Contract.seq step46 step47))))))

theorem chain48 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 203) (pcAt base 235)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11972621413014756705924586149611790496976688172029417, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 401734511064747568885490523085290650629050488853565377351407, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step48 : Contract E (pcAt base 203) (pcAt base 207)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 11972621413014756705924586149611790496976688172029417, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 766247770432944429179173513575154591806508043009882688, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block48 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 48) (d := 2) (a := 2) (n := 6) (ks := [5192296858534827628530496329220095, 16383, 11972621413014756705924586149611790496976688172029417, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block48_out b48_g_206 b48_g_205 b48_g_204
    rw [mov32, addSP, addSP]
    rfl
  have step49 : Contract E (pcAt base 207) (pcAt base 211)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 766247770432944429179173513575154591806508043009882688, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 766247770432944429179173513575154591806508043009882693, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block49 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 49) (d := 2) (a := 2) (b := 5) (ks := [5192296858534827628530496329220095, 16383, 766247770432944429179173513575154591806508043009882688, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block49_out b49_g_210 b49_g_209 b49_g_208
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step50 : Contract E (pcAt base 211) (pcAt base 215)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 766247770432944429179173513575154591806508043009882693, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 784637716923335095479473677900958302009864236042119877632, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block50 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 50) (d := 2) (a := 2) (n := 10) (ks := [5192296858534827628530496329220095, 16383, 766247770432944429179173513575154591806508043009882693, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block50_out b50_g_214 b50_g_213 b50_g_212
    rw [mov32, addSP, addSP]
    rfl
  have step51 : Contract E (pcAt base 215) (pcAt base 219)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 784637716923335095479473677900958302009864236042119877632, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 784637716923335095479473677900958302009864236042119877639, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block51 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 51) (d := 2) (a := 2) (b := 6) (ks := [5192296858534827628530496329220095, 16383, 784637716923335095479473677900958302009864236042119877632, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block51_out b51_g_218 b51_g_217 b51_g_216
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step52 : Contract E (pcAt base 219) (pcAt base 223)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 784637716923335095479473677900958302009864236042119877639, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 12554203470773361527671578846415332832157827776673918042224, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block52 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 52) (d := 2) (a := 2) (n := 4) (ks := [5192296858534827628530496329220095, 16383, 784637716923335095479473677900958302009864236042119877639, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block52_out b52_g_222 b52_g_221 b52_g_220
    rw [mov32, addSP, addSP]
    rfl
  have step53 : Contract E (pcAt base 223) (pcAt base 227)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 12554203470773361527671578846415332832157827776673918042224, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 12554203470773361527671578846415332832157827776673918042231, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block53 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 53) (d := 2) (a := 2) (b := 6) (ks := [5192296858534827628530496329220095, 16383, 12554203470773361527671578846415332832157827776673918042224, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block53_out b53_g_226 b53_g_225 b53_g_224
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step54 : Contract E (pcAt base 227) (pcAt base 231)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 12554203470773361527671578846415332832157827776673918042231, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 401734511064747568885490523085290650629050488853565377351392, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block54 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 54) (d := 2) (a := 2) (n := 5) (ks := [5192296858534827628530496329220095, 16383, 12554203470773361527671578846415332832157827776673918042231, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block54_out b54_g_230 b54_g_229 b54_g_228
    rw [mov32, addSP, addSP]
    rfl
  have step55 : Contract E (pcAt base 231) (pcAt base 235)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 401734511064747568885490523085290650629050488853565377351392, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 401734511064747568885490523085290650629050488853565377351407, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block55 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 55) (d := 2) (a := 2) (b := 10) (ks := [5192296858534827628530496329220095, 16383, 401734511064747568885490523085290650629050488853565377351392, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block55_out b55_g_234 b55_g_233 b55_g_232
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  exact Contract.seq step48 (Contract.seq step49 (Contract.seq step50 (Contract.seq step51 (Contract.seq step52 (Contract.seq step53 (Contract.seq step54 step55))))))

theorem chain56 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 235) (pcAt base 267)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 401734511064747568885490523085290650629050488853565377351407, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 210624583337114373395836055367340864637003622700058084560814974141, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step56 : Contract E (pcAt base 235) (pcAt base 239)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 401734511064747568885490523085290650629050488853565377351407, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 6427752177035961102167848369364650410064807821657046037622512, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block56 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 56) (d := 2) (a := 2) (n := 4) (ks := [5192296858534827628530496329220095, 16383, 401734511064747568885490523085290650629050488853565377351407, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block56_out b56_g_238 b56_g_237 b56_g_236
    rw [mov32, addSP, addSP]
    rfl
  have step57 : Contract E (pcAt base 239) (pcAt base 243)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 6427752177035961102167848369364650410064807821657046037622512, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 6427752177035961102167848369364650410064807821657046037622527, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block57 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 57) (d := 2) (a := 2) (b := 10) (ks := [5192296858534827628530496329220095, 16383, 6427752177035961102167848369364650410064807821657046037622512, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block57_out b57_g_242 b57_g_241 b57_g_240
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step58 : Contract E (pcAt base 243) (pcAt base 247)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 6427752177035961102167848369364650410064807821657046037622527, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 205688069665150755269371147819668813122073850293025473203920864, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block58 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 58) (d := 2) (a := 2) (n := 5) (ks := [5192296858534827628530496329220095, 16383, 6427752177035961102167848369364650410064807821657046037622527, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block58_out b58_g_246 b58_g_245 b58_g_244
    rw [mov32, addSP, addSP]
    rfl
  have step59 : Contract E (pcAt base 247) (pcAt base 251)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 205688069665150755269371147819668813122073850293025473203920864, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 205688069665150755269371147819668813122073850293025473203920873, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block59 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 59) (d := 2) (a := 2) (b := 7) (ks := [5192296858534827628530496329220095, 16383, 205688069665150755269371147819668813122073850293025473203920864, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block59_out b59_g_250 b59_g_249 b59_g_248
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step60 : Contract E (pcAt base 251) (pcAt base 255)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 205688069665150755269371147819668813122073850293025473203920873, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 13164036458569648337239753460458804039812726418753630285050935872, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block60 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 60) (d := 2) (a := 2) (n := 6) (ks := [5192296858534827628530496329220095, 16383, 205688069665150755269371147819668813122073850293025473203920873, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block60_out b60_g_254 b60_g_253 b60_g_252
    rw [mov32, addSP, addSP]
    rfl
  have step61 : Contract E (pcAt base 255) (pcAt base 259)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 13164036458569648337239753460458804039812726418753630285050935872, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 13164036458569648337239753460458804039812726418753630285050935883, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block61 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 61) (d := 2) (a := 2) (b := 8) (ks := [5192296858534827628530496329220095, 16383, 13164036458569648337239753460458804039812726418753630285050935872, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block61_out b61_g_258 b61_g_257 b61_g_256
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step62 : Contract E (pcAt base 259) (pcAt base 263)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 13164036458569648337239753460458804039812726418753630285050935883, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 210624583337114373395836055367340864637003622700058084560814974128, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block62 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 62) (d := 2) (a := 2) (n := 4) (ks := [5192296858534827628530496329220095, 16383, 13164036458569648337239753460458804039812726418753630285050935883, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block62_out b62_g_262 b62_g_261 b62_g_260
    rw [mov32, addSP, addSP]
    rfl
  have step63 : Contract E (pcAt base 263) (pcAt base 267)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 210624583337114373395836055367340864637003622700058084560814974128, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 210624583337114373395836055367340864637003622700058084560814974141, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block63 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 63) (d := 2) (a := 2) (b := 9) (ks := [5192296858534827628530496329220095, 16383, 210624583337114373395836055367340864637003622700058084560814974128, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block63_out b63_g_266 b63_g_265 b63_g_264
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  exact Contract.seq step56 (Contract.seq step57 (Contract.seq step58 (Contract.seq step59 (Contract.seq step60 (Contract.seq step61 (Contract.seq step62 step63))))))

theorem chain64 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 267) (pcAt base 299)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 210624583337114373395836055367340864637003622700058084560814974141, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 7067388259113537318333190002971674063283542741642755394446115914399301849, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step64 : Contract E (pcAt base 267) (pcAt base 271)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 210624583337114373395836055367340864637003622700058084560814974141, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 6739986666787659948666753771754907668384115926401858705946079172512, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block64 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 64) (d := 2) (a := 2) (n := 5) (ks := [5192296858534827628530496329220095, 16383, 210624583337114373395836055367340864637003622700058084560814974141, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block64_out b64_g_270 b64_g_269 b64_g_268
    rw [mov32, addSP, addSP]
    rfl
  have step65 : Contract E (pcAt base 271) (pcAt base 275)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 6739986666787659948666753771754907668384115926401858705946079172512, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 6739986666787659948666753771754907668384115926401858705946079172515, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block65 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 65) (d := 2) (a := 2) (b := 4) (ks := [5192296858534827628530496329220095, 16383, 6739986666787659948666753771754907668384115926401858705946079172512, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block65_out b65_g_274 b65_g_273 b65_g_272
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step66 : Contract E (pcAt base 275) (pcAt base 279)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 6739986666787659948666753771754907668384115926401858705946079172515, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 431359146674410236714672241392314090776583419289718957180549067040960, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block66 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 66) (d := 2) (a := 2) (n := 6) (ks := [5192296858534827628530496329220095, 16383, 6739986666787659948666753771754907668384115926401858705946079172515, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block66_out b66_g_278 b66_g_277 b66_g_276
    rw [mov32, addSP, addSP]
    rfl
  have step67 : Contract E (pcAt base 279) (pcAt base 283)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 431359146674410236714672241392314090776583419289718957180549067040960, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 431359146674410236714672241392314090776583419289718957180549067040973, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block67 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 67) (d := 2) (a := 2) (b := 9) (ks := [5192296858534827628530496329220095, 16383, 431359146674410236714672241392314090776583419289718957180549067040960, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block67_out b67_g_282 b67_g_281 b67_g_280
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step68 : Contract E (pcAt base 283) (pcAt base 287)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 431359146674410236714672241392314090776583419289718957180549067040973, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 441711766194596082395824375185729628955221421352672212152882244649956352, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block68 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 68) (d := 2) (a := 2) (n := 10) (ks := [5192296858534827628530496329220095, 16383, 431359146674410236714672241392314090776583419289718957180549067040973, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block68_out b68_g_286 b68_g_285 b68_g_284
    rw [mov32, addSP, addSP]
    rfl
  have step69 : Contract E (pcAt base 287) (pcAt base 291)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 441711766194596082395824375185729628955221421352672212152882244649956352, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 441711766194596082395824375185729628955221421352672212152882244649956365, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block69 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 69) (d := 2) (a := 2) (b := 9) (ks := [5192296858534827628530496329220095, 16383, 441711766194596082395824375185729628955221421352672212152882244649956352, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block69_out b69_g_290 b69_g_289 b69_g_288
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step70 : Contract E (pcAt base 291) (pcAt base 295)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 441711766194596082395824375185729628955221421352672212152882244649956365, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 7067388259113537318333190002971674063283542741642755394446115914399301840, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block70 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 70) (d := 2) (a := 2) (n := 4) (ks := [5192296858534827628530496329220095, 16383, 441711766194596082395824375185729628955221421352672212152882244649956365, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block70_out b70_g_294 b70_g_293 b70_g_292
    rw [mov32, addSP, addSP]
    rfl
  have step71 : Contract E (pcAt base 295) (pcAt base 299)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 7067388259113537318333190002971674063283542741642755394446115914399301840, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 7067388259113537318333190002971674063283542741642755394446115914399301849, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block71 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 71) (d := 2) (a := 2) (b := 7) (ks := [5192296858534827628530496329220095, 16383, 7067388259113537318333190002971674063283542741642755394446115914399301840, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block71_out b71_g_298 b71_g_297 b71_g_296
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  exact Contract.seq step64 (Contract.seq step65 (Contract.seq step66 (Contract.seq step67 (Contract.seq step68 (Contract.seq step69 (Contract.seq step70 step71))))))

theorem chain72 (c : Code E base mul sq) (budget : Budget E s p) (h20 : g₀[20] = p + 96#64) :
    Contract E (pcAt base 299) (pcAt base 323)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 7067388259113537318333190002971674063283542741642755394446115914399301849, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 115792089237316195423570985008687907852837564279074904382605163141518161494335, 1, 3, 5, 7, 9, 11, 13, 15]) := by
  have step72 : Contract E (pcAt base 299) (pcAt base 303)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 7067388259113537318333190002971674063283542741642755394446115914399301849, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 3618502788666131106986593281521497120401173883721090761956411348172442546688, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block72 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 72) (d := 2) (a := 2) (n := 9) (ks := [5192296858534827628530496329220095, 16383, 7067388259113537318333190002971674063283542741642755394446115914399301849, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block72_out b72_g_302 b72_g_301 b72_g_300
    rw [mov32, addSP, addSP]
    rfl
  have step73 : Contract E (pcAt base 303) (pcAt base 307)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 3618502788666131106986593281521497120401173883721090761956411348172442546688, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 3618502788666131106986593281521497120401173883721090761956411348172442546697, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block73 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 73) (d := 2) (a := 2) (b := 7) (ks := [5192296858534827628530496329220095, 16383, 3618502788666131106986593281521497120401173883721090761956411348172442546688, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block73_out b73_g_306 b73_g_305 b73_g_304
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step74 : Contract E (pcAt base 307) (pcAt base 311)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 3618502788666131106986593281521497120401173883721090761956411348172442546697, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 57896044618658097711785492504343953926418782139537452191302581570759080747152, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block74 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 74) (d := 2) (a := 2) (n := 4) (ks := [5192296858534827628530496329220095, 16383, 3618502788666131106986593281521497120401173883721090761956411348172442546697, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block74_out b74_g_310 b74_g_309 b74_g_308
    rw [mov32, addSP, addSP]
    rfl
  have step75 : Contract E (pcAt base 311) (pcAt base 315)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 57896044618658097711785492504343953926418782139537452191302581570759080747152, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 57896044618658097711785492504343953926418782139537452191302581570759080747167, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block75 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 75) (d := 2) (a := 2) (b := 10) (ks := [5192296858534827628530496329220095, 16383, 57896044618658097711785492504343953926418782139537452191302581570759080747152, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block75_out b75_g_314 b75_g_313 b75_g_312
    rw [add20, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), h, BitVec.add_assoc, addSP, addSP]
    rfl
  have step76 : Contract E (pcAt base 315) (pcAt base 319)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 57896044618658097711785492504343953926418782139537452191302581570759080747167, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 115792089237316195423570985008687907852837564279074904382605163141518161494334, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block76 E c.good c.det s base g p none V c.inv {}) ?_)
      (sqrCall (i := 76) (d := 2) (a := 2) (n := 1) (ks := [5192296858534827628530496329220095, 16383, 57896044618658097711785492504343953926418782139537452191302581570759080747167, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block76_out b76_g_318 b76_g_317 b76_g_316
    rw [mov32, addSP, addSP]
    rfl
  have step77 : Contract E (pcAt base 319) (pcAt base 323)
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 115792089237316195423570985008687907852837564279074904382605163141518161494334, 1, 3, 5, 7, 9, 11, 13, 15])
      (Live s p U g₀ x [5192296858534827628530496329220095, 16383, 115792089237316195423570985008687907852837564279074904382605163141518161494335, 1, 3, 5, 7, 9, 11, 13, 15]) := by
    refine Contract.seq (prepare h20 (fun g V => block77 E c.good c.det s base g p none V c.inv {}) ?_)
      (mulCall (i := 77) (d := 2) (a := 2) (b := 3) (ks := [5192296858534827628530496329220095, 16383, 115792089237316195423570985008687907852837564279074904382605163141518161494334, 1, 3, 5, 7, 9, 11, 13, 15])
        c budget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro g V h
    unfold block77_out b77_g_322 b77_g_321 b77_g_320
    rw [addSP, addSP, addSP]
    rfl
  exact Contract.seq step72 (Contract.seq step73 (Contract.seq step74 (Contract.seq step75 (Contract.seq step76 step77))))
end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
end
