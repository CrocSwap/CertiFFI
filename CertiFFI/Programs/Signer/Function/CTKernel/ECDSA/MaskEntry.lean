/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignInnerBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Cursor
public import CertiFFI.Card.Walk.Compare

/-! Set up the verifier and its conditional output copy. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31)
  (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Walk.Bytes)


private theorem moveX (u : Vector (BitVec 64) 31) (dst x : BitVec 5) :
    (LogicalShift.result .LogicalOp_ORR false ⟨1#1,dst,31#5,x,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr u)).1 =
      IsaWitness.Release.Export.KitL1.rd64G x u := by
  change 0#64 ||| (IsaWitness.Release.Export.KitL1.rd64G x u <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero,BitVec.zero_or]

attribute [local simp] block10_out b10_g_109 b10_g_110 b10_g_111 b10_g_112 b10_g_113
  LogicalShift.Orr.operands block11_out b11_g_115 b11_g_116

theorem args :
    let t := block10_out base g sp fl V
    t.g[0] = g[21] ∧ t.g[1] = g[20] ∧ t.g[2] = t.g[22] ∧ t.g[19] = g[19] := by
  simp (disch := decide) [moveX, read64]

theorem pointer :
    (block10_out base g sp fl V).g[22] = (sp + 4#64) ||| 1#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.logicalImmG, IsaWitness.Release.Export.KitL1.logicalOperandG, LogicalImm.width,
    read64, IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  simp [LogicalImm.applyOp, Sail.BitVec.zeroExtend]
  apply congrArg (fun m : BitVec 64 => (sp + 4#64) ||| m)
  decide +kernel

theorem payloadPtr (aligned : sp.toNat % 16 = 0) :
    (block10_out base g sp fl V).g[22] = sp + 5#64 := by
  rw [pointer, ← BitVec.add_eq_or_of_and_eq_zero]
  · rw [BitVec.add_assoc]
    rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add]
    change ((sp.toNat + 4) % 2^64 &&& 1) = 0
    rw [Nat.and_one_is_mod]
    omega

theorem setup :
    let t := block11_out base g sp fl V
    t.g[0] = g[0] ∧ t.g[19] = g[19] ∧ t.g[22] = g[22] ∧ t.g[8] = 65#64 := by
  simp (disch := decide)
  change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,65,8⟩ (Vector.replicate 31 0) = _
  decide +kernel

theorem value (ok : Bool) (ret : g[0] = if ok then 1#64 else 0#64) :
    lowByte (low (block11_out base g sp fl V).g[9]) = if ok then 255#8 else 0#8 := by
  have zr (u : Vector (BitVec 64) 31) : AddSubShift.rd32 31#5 (IsaWitness.Release.Export.KitL1.onGpr u) = 0#32 := rfl
  have rd (u : Vector (BitVec 64) 31) : AddSubShift.rd32 0#5 (IsaWitness.Release.Export.KitL1.onGpr u) = low u[0] := rfl
  simp (disch := decide) [AddSubShift.result,zr,rd,ret]
  cases ok <;> decide +kernel

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask
end
