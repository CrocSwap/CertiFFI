/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeBlocks

/-! The envelope restores the incoming DIT from bit 24 and erases its
saved slot. The last pair load must preserve the constant NZCV. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
open CertiFFI.Card Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignEnvelopeBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (dit ssbs : BitVec 1) (V : Walk.Bytes)
  (old : BitVec 1) (fp lr : BitVec 64)

def finish := block3_out base g sp fl dit ssbs V (0#39 +++ old +++ 0#24) fp lr

private theorem cmp (r : Vector (BitVec 64) 31) :
    (AddSubShift.result true true ⟨1,0,31,0,31,31⟩ (IsaWitness.Release.Export.KitL1.onGpr r)).2 = 6#4 := by
  change (AddSubShift.result true true ⟨1,0,31,0,31,31⟩ (IsaWitness.Release.Export.KitL1.onGpr (Vector.replicate 31 0))).2 = _
  decide +kernel

theorem flags : (finish base g sp fl dit ssbs V old fp lr).fl = some 6#4 := by
  simp only [finish,block3_out,b3_fl_33,cmp]

theorem stack : b3_sp_15 base g sp fl dit ssbs V (0#39 +++ old +++ 0#24) fp lr =
    sp + 4096#64 := by
  unfold b3_sp_15
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

theorem popped : (finish base g sp fl dit ssbs V old fp lr).sp = sp + 4128#64 := by
  simp only [finish,block3_out,b3_sp_40,stack]
  change sp + 4096#64 + 32#64 = _
  bv_omega

private theorem read16 (r : Vector (BitVec 64) 31) (x : BitVec 64) :
    IsaWitness.Release.Export.KitL1.rd64G 16#5 (r.setIfInBounds 16 x) = x := by
  simp [IsaWitness.Release.Export.KitL1.rd64G]

theorem restored :
    (finish base g sp fl dit ssbs V old fp lr).dit = old ∧
    (finish base g sp fl dit ssbs V old fp lr).ssbs = 1#1 := by
  simp only [finish,block3_out,b3_dit_36,b3_g_34,b3_ssbs_38]
  rw [read16]
  have h : old = 0#1 ∨ old = 1#1 := by bv_omega
  rcases h with rfl|rfl <;> decide +kernel

def erase (V : Walk.Bytes) (p : BitVec 64) := Walk.patch V p 8 (fun _ => 0#8)

theorem erased :
    b3_V_35 base g sp fl dit ssbs V (0#39 +++ old +++ 0#24) fp lr =
      erase V (sp + 4096#64 + 16#64) := by
  simp only [b3_V_35,baseOf,stack]
  change Walk.patch V (sp + 4096#64 + 16#64) 8 (fun j => (0#64).extractLsb' (8*j) 8) = _
  simp [erase]

private theorem clear (r : Vector (BitVec 64) 31) (rd : BitVec 5) :
    (LogicalShift.result .LogicalOp_ORR false ⟨1#1,rd,31#5,31#5,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr r)).1 = 0#64 := by
  change (LogicalShift.result .LogicalOp_ORR false ⟨1,0,31,31,0,0⟩
    (IsaWitness.Release.Export.KitL1.onGpr (Vector.replicate 31 0))).1 = _
  decide +kernel

attribute [local simp] finish block3_out b3_g_40 b3_g_37 b3_g_34 b3_g_33
  b3_g_32 b3_g_31 b3_g_30 b3_g_29 b3_g_28 b3_g_27 b3_g_26 b3_g_25 b3_g_24 b3_g_23 b3_g_22 b3_g_21 b3_g_20 b3_g_19 b3_g_18 b3_g_17 b3_g_16
  LogicalShift.Orr.operands clear

theorem preserved (j : Fin 31) (a : j.val = 0 ∨ 19 ≤ j.val) (b : j.val ≤ 28) :
    (finish base g sp fl dit ssbs V old fp lr).g[j.val] = g[j.val] := by
  simp (disch := omega)

theorem pairRestored :
    (finish base g sp fl dit ssbs V old fp lr).g[29] = fp ∧
    (finish base g sp fl dit ssbs V old fp lr).g[30] = lr := by
  simp

theorem zeroed (j : Fin 31) (a : 1 ≤ j.val) (b : j.val ≤ 18) :
    (finish base g sp fl dit ssbs V old fp lr).g[j.val] = 0#64 := by
  simp (disch := omega)
  simp only [Vector.getElem_setIfInBounds]
  have cases : j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp only [h] <;> rfl

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
