/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Bodies
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Key

/-! Register effects between verifier calls. Offsets are relative to the
496-byte local frame. The frame pointer is 432 bytes above its base. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

theorem delta (d n m : BitVec 5) :
    (AddSubShift.result false true ⟨1#1,0#2,m,0#6,n,d⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd64G n g - IsaWitness.Release.Export.KitL1.rd64G m g := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G n g)
    (AddSubImm.opnd2 true (IsaWitness.Release.Export.KitL1.rd64G m g <<< (0 : Nat))) (AddSubImm.cin true)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_sub64, BitVec.shiftLeft_zero]

private theorem one : IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0#1,0#2,1#16,21#5⟩ g = 1#64 := by
  change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,1,21⟩ (Vector.replicate 31 0) = _
  decide +kernel

private theorem read29 (pc : BitVec 64) :
    IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs pc g sp 0#4) = g[29] := rfl

private theorem read20 (pc : BitVec 64) :
    IsaWitness.Release.Export.KitL1.op64U 20#5 (snapRegs pc g sp 0#4) = g[20] := rfl

theorem band (d n m : BitVec 5) :
    (LogicalShift.result .LogicalOp_AND false ⟨1#1,d,n,m,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd64G n g &&& IsaWitness.Release.Export.KitL1.rd64G m g := by
  change IsaWitness.Release.Export.KitL1.rd64G n g &&& (IsaWitness.Release.Export.KitL1.rd64G m g <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero]

attribute [local simp] LogicalShift.And.operands LogicalShift.Orr.operands

private theorem offset32 :
    sp + 432#64 - AddSubImm.immOf 32#12 0#1 = sp + 400#64 := by
  change sp + 432#64 - 32#64 = _
  bv_omega

private theorem offset64 :
    sp + 432#64 - AddSubImm.immOf 64#12 0#1 = sp + 368#64 := by
  change sp + 432#64 - 64#64 = _
  bv_omega

private theorem offset96 :
    sp + 432#64 - AddSubImm.immOf 96#12 0#1 = sp + 336#64 := by
  change sp + 432#64 - 96#64 = _
  bv_omega

private theorem offset128 :
    sp + 432#64 - AddSubImm.immOf 128#12 0#1 = sp + 304#64 := by
  change sp + 432#64 - 128#64 = _
  bv_omega

attribute [local simp] block1_out b1_g_12 b1_g_13 b1_g_14

theorem args1 (fp : g[29] = sp + 432#64) :
    let v := block1_out base g sp fl V
    v.g[0] = sp + 400#64 ∧
    v.g[21] = 1#64 ∧
    v.g[22] = 1#64 - g[0] := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,delta,read64,one,offset32] <;>
    repeat' first | rfl | constructor

theorem keep1 (i : Fin 31) (lo : 19 ≤ i.val) (h21 : i.val ≠ 21) (h22 : i.val ≠ 22) :
    (block1_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block2_out b2_g_16 b2_g_17 b2_g_18 b2_g_19

theorem args2 (fp : g[29] = sp + 432#64) :
    let v := block2_out base g sp fl V
    v.g[0] = sp + 336#64 ∧
    v.g[1] = g[20] ∧
    v.g[22] = (g[21] - g[0]) &&& g[22] := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,delta,read64,band,moveX,offset96] <;>
    repeat' first | rfl | constructor

theorem keep2 (i : Fin 31) (lo : 19 ≤ i.val) (h22 : i.val ≠ 22) :
    (block2_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block3_out b3_g_21 b3_g_22

theorem args3 (fp : g[29] = sp + 432#64) :
    let v := block3_out base g sp fl V
    v.g[0] = sp + 336#64 ∧
    v.g[23] = g[21] - g[0] := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,delta,read64,offset96] <;>
    repeat' first | rfl | constructor

theorem keep3 (i : Fin 31) (lo : 19 ≤ i.val) (h23 : i.val ≠ 23) :
    (block3_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block4_out b4_g_24 b4_g_25 b4_g_26 b4_g_27 b4_g_28

theorem args4 (fp : g[29] = sp + 432#64) :
    let v := block4_out base g sp fl V
    v.g[0] = sp + 304#64 ∧
    v.g[1] = g[20] + 32#64 ∧
    v.g[22] = g[22] &&& (g[23] &&& (g[21] - g[0])) := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,read20,delta,read64,band,offset128] <;>
    repeat' first | rfl | constructor

theorem keep4 (i : Fin 31) (lo : 19 ≤ i.val) (h22 : i.val ≠ 22) :
    (block4_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block5_out b5_g_30 b5_g_31

theorem args5 (fp : g[29] = sp + 432#64) :
    let v := block5_out base g sp fl V
    v.g[0] = sp + 304#64 ∧
    v.g[20] = g[21] - g[0] := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,delta,read64,offset128] <;>
    repeat' first | rfl | constructor

theorem keep5 (i : Fin 31) (lo : 19 ≤ i.val) (h20 : i.val ≠ 20) :
    (block5_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block6_out b6_g_33 b6_g_34 b6_g_35

theorem args6 (fp : g[29] = sp + 432#64) :
    let v := block6_out base g sp fl V
    v.g[0] = sp + 304#64 ∧
    v.g[20] = g[20] &&& (g[21] - g[0]) := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,delta,read64,band,offset128] <;>
    repeat' first | rfl | constructor

theorem keep6 (i : Fin 31) (lo : 19 ≤ i.val) (h20 : i.val ≠ 20) :
    (block6_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block7_out b7_g_37 b7_g_38 b7_g_39 b7_g_40 b7_g_41

theorem args7 (fp : g[29] = sp + 432#64) :
    let v := block7_out base g sp fl V
    v.g[0] = sp + 368#64 ∧
    v.g[1] = g[19] ∧
    v.g[20] = g[22] &&& (g[20] &&& (g[21] - g[0])) := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,delta,read64,band,moveX,offset64] <;>
    repeat' first | rfl | constructor

theorem keep7 (i : Fin 31) (lo : 19 ≤ i.val) (h20 : i.val ≠ 20) :
    (block7_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block8_out b8_g_43 b8_g_44

theorem args8 (fp : g[29] = sp + 432#64) :
    let v := block8_out base g sp fl V
    v.g[0] = sp + 208#64 ∧
    v.g[1] = sp + 400#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,offset32] <;>
    repeat' first | rfl | constructor

theorem keep8 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block8_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block9_out b9_g_46 b9_g_47

theorem args9 :
    let v := block9_out base g sp fl V
    v.g[0] = sp + 40#64 ∧
    v.g[1] = sp + 208#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64] <;>
    repeat' first | rfl | constructor

theorem keep9 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block9_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block10_out b10_g_49 b10_g_50

theorem args10 (fp : g[29] = sp + 432#64) :
    let v := block10_out base g sp fl V
    v.g[0] = sp + 304#64 ∧
    v.g[1] = sp + 304#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,offset128] <;>
    repeat' first | rfl | constructor

theorem keep10 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block10_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block11_out b11_g_52 b11_g_53 b11_g_54

theorem args11 (fp : g[29] = sp + 432#64) :
    let v := block11_out base g sp fl V
    v.g[0] = sp + 368#64 ∧
    v.g[1] = sp + 368#64 ∧
    v.g[2] = sp + 304#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,offset64,offset128] <;>
    repeat' first | rfl | constructor

theorem keep11 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block11_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block12_out b12_g_56 b12_g_57 b12_g_58

theorem args12 (fp : g[29] = sp + 432#64) :
    let v := block12_out base g sp fl V
    v.g[0] = sp + 400#64 ∧
    v.g[1] = sp + 336#64 ∧
    v.g[2] = sp + 304#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,offset32,offset96,offset128] <;>
    repeat' first | rfl | constructor

theorem keep12 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block12_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block13_out b13_g_60 b13_g_61

theorem args13 (fp : g[29] = sp + 432#64) :
    let v := block13_out base g sp fl V
    v.g[0] = sp + 208#64 ∧
    v.g[1] = sp + 368#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,offset64] <;>
    repeat' first | rfl | constructor

theorem keep13 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block13_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block14_out b14_g_63 b14_g_64 b14_g_65

theorem args14 (fp : g[29] = sp + 432#64) :
    let v := block14_out base g sp fl V
    v.g[0] = sp + 112#64 ∧
    v.g[1] = sp + 40#64 ∧
    v.g[2] = sp + 400#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,offset32] <;>
    repeat' first | rfl | constructor

theorem keep14 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block14_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block15_out b15_g_67 b15_g_68 b15_g_69

theorem args15 :
    let v := block15_out base g sp fl V
    v.g[0] = sp + 208#64 ∧
    v.g[1] = sp + 208#64 ∧
    v.g[2] = sp + 112#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64] <;>
    repeat' first | rfl | constructor

theorem keep15 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block15_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block16_out b16_g_71 b16_g_72

theorem args16 :
    let v := block16_out base g sp fl V
    v.g[0] = sp + 40#64 ∧
    v.g[1] = sp + 208#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64] <;>
    repeat' first | rfl | constructor

theorem keep16 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block16_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block17_out b17_g_74 b17_g_75

theorem args17 :
    let v := block17_out base g sp fl V
    v.g[0] = sp + 8#64 ∧
    v.g[1] = sp + 40#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64] <;>
    repeat' first | rfl | constructor

theorem keep17 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block17_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

attribute [local simp] block18_out b18_g_77 b18_g_78

theorem args18 (fp : g[29] = sp + 432#64) :
    let v := block18_out base g sp fl V
    v.g[0] = sp + 304#64 ∧
    v.g[1] = sp + 8#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp,offset128] <;>
    repeat' first | rfl | constructor

theorem keep18 (i : Fin 31) (lo : 19 ≤ i.val) :
    (block18_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
