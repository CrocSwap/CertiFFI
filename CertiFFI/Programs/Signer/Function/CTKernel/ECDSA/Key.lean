/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.RoundArgs

/-! Decoder overflow and the scalar zero-test are single-bit results.
The generated branch sends either rejection to the common zero block. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def bit (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

attribute [local simp] block1_out b1_g_15 b1_g_16 b1_g_17 block2_out b2_g_19 b2_g_20
  LogicalShift.Ands.operands block3_out b3_g_22 b3_g_23 b3_g_24 b3_g_25 b3_g_26
  LogicalShift.Orr.operands

private theorem subRead (r : BitVec 5) (hr : r.toNat < 31) :
    AddSubShift.rd64 r (IsaWitness.Release.Export.KitL1.onGpr g) = g[r.toNat] := read64 g r hr

private theorem one : IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0#1,0#2,1#16,24#5⟩ g = 1#64 := by
  change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,1,24⟩ (Vector.replicate 31 0) = _
  decide +kernel

theorem checkArgs (ov : Bool) (ret : g[0] = bit ov) :
    let v := block1_out base g sp fl V
    v.g[24] = 1#64 ∧ v.g[25] = bit (!ov) ∧ v.g[0] = sp + 104#64 := by
  simp (disch := decide) [one,AddSubShift.result,subRead,ret,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  refine ⟨?_,rfl⟩
  cases ov <;> decide +kernel

theorem checkRegs (i : Fin 31) (lo : 19 ≤ i.val) (p : i.val ≠ 24) (q : i.val ≠ 25) :
    (block1_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

theorem reject (ov zero : Bool) (ret : g[0] = bit zero) (a : g[24] = 1#64)
    (b : g[25] = bit (!ov)) :
    condHolds 0#4 (b2_fl_20 base g sp fl V) = (ov || zero) := by
  simp (disch := decide) [b2_fl_20,LogicalShift.result,AddSubShift.result,subRead,ret,a,b]
  cases ov <;> cases zero <;> decide +kernel

theorem branchRegs (i : Fin 31) (lo : 19 ≤ i.val) :
    (block2_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

private theorem read29 (pc : BitVec 64) :
    IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs pc g sp 0#4) = g[29] := rfl

theorem initArgs (fp : g[29] = sp + 208#64) :
    let v := block3_out base g sp fl V
    v.g[0] = sp + 140#64 ∧ v.g[1] = g[21] ∧ v.g[2] = g[20] ∧
    v.g[3] = g[23] ∧ low v.g[4] = low g[22] := by
  simp (disch := decide) [moveX,read64,mov,read,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp]
  change sp + 208#64 - 68#64 = _
  bv_omega

theorem initRegs (i : Fin 31) (lo : 19 ≤ i.val) :
    (block3_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
end
