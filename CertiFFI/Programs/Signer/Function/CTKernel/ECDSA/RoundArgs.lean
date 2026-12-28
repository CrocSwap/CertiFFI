/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Retry
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextFront

/-! Argument setup for the two calls in every retry iteration. The
DRBG starts 68 bytes below x29, at byte 140 of the frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

attribute [local simp] block4_out b4_g_28 block5_out b5_g_29 b5_g_30
  block6_out b6_g_32 b6_g_33 b6_g_34 b6_g_35 LogicalShift.Orr.operands

theorem startCount : (block4_out base g sp fl V).g[22] = 256#64 := by
  simp
  change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,256,22⟩ (Vector.replicate 31 0) = _
  decide +kernel

theorem startRegs (i : Fin 31) (ne : i.val ≠ 22) :
    (block4_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

private theorem read29 (pc : BitVec 64) :
    IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs pc g sp 0#4) = g[29] := rfl

theorem nextArgs (fp : g[29] = sp + 208#64) :
    let v := block5_out base g sp fl V
    v.g[0] = sp + 72#64 ∧ v.g[1] = sp + 140#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,fp]
  refine ⟨rfl,?_⟩
  change sp + 208#64 - 68#64 = _
  bv_omega

theorem nextRegs (i : Fin 31) (lo : 19 ≤ i.val) :
    (block5_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

theorem attemptArgs :
    let v := block6_out base g sp fl V
    v.g[0] = sp + 4#64 ∧ v.g[1] = g[21] ∧ v.g[2] = g[20] ∧ v.g[3] = sp + 72#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,moveX,read64]
  exact ⟨rfl,rfl⟩

theorem attemptRegs (i : Fin 31) (lo : 19 ≤ i.val) :
    (block6_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
