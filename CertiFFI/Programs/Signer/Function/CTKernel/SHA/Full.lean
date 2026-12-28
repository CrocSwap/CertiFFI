/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Stream
public import CertiFFI.Card.Walk.Compare
public import CertiFFI.Card.Walk.WordResult

/-! Message pointer, remaining length and guard arithmetic of the HMAC block loop. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Full
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtHmacSha256Blocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

theorem lowWidth (v : BitVec 64) : low v = v.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rfl

private theorem moveX (u : Vector (BitVec 64) 31) (dst x : BitVec 5) :
    (LogicalShift.result .LogicalOp_ORR false ⟨1#1,dst,31#5,x,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr u)).1 =
      IsaWitness.Release.Export.KitL1.rd64G x u := by
  change 0#64 ||| (IsaWitness.Release.Export.KitL1.rd64G x u <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

theorem guard :
    condHolds 3#4 (b3_fl_47 base g sp fl V) = decide ((low g[21]).toNat < 64) := by
  rw [lowWidth]
  exact (Walk.Counter.compare32 ⟨0,31,21,64,0⟩ (snapRegs (pcAt base 46) g sp 0#4)
    (by decide)).1

theorem unchanged : (block3_out base g sp fl V).g = g := by
  simp [block3_out,b3_g_47,Vector.setIfInBounds, Array.setIfInBounds]

theorem beginFull :
    let t := block4_out base g sp fl V
    t.g[23] = g[22] ∧ low t.g[24] = low g[21] := by
  simp (disch := decide) [block4_out,b4_g_50,b4_g_49,LogicalShift.Orr.operands,moveX,
    read64,mov,read]

theorem args :
    let t := block5_out base g sp fl V
    t.g[0] = sp + 8#64 ∧ t.g[1] = g[23] := by
  simp (disch := decide) [block5_out,b5_g_52,b5_g_51,LogicalShift.Orr.operands,moveX,
    read64,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  <;> rfl

theorem cursors :
    let t := block6_out base g sp fl V
    t.g[23] = g[23] + 64#64 ∧ low t.g[24] = low g[24] - 64#32 := by
  simp (disch := decide) [block6_out,b6_g_56,b6_g_55,b6_g_54,
    IsaWitness.Release.Export.KitL1.addSubImmU_val64,IsaWitness.Release.Export.KitL1.addSubImmU_val32]
  constructor
  · have extract (r : Vector (BitVec 64) 31) :
        IsaWitness.Release.Export.KitL1.op64U 23#5 (snapRegs (pcAt base 54) r sp 0#4) = r[23] := rfl
    rw [extract]
    simp
    <;> rfl
  · change low (((g[24].setWidth 32) - 64#32).setWidth 64) = _
    rw [low_widen,lowWidth]

theorem more :
    condHolds 8#4 (b6_fl_56 base g sp fl V) =
      decide (63 < (low (block6_out base g sp fl V).g[24]).toNat) := by
  rw [lowWidth]
  have cmp := (Walk.Counter.compare32 ⟨0,31,24,63,0⟩
    (snapRegs (pcAt base 55) (b6_g_55 base g sp fl V) sp 0#4) (by decide)).2.1
  simp only [block6_out,b6_g_56,Vector.getElem_setIfInBounds,
    show (31 = 24) = False by decide, ↓reduceIte]
  exact cmp

theorem small :
    let t := block8_out base g sp fl V
    t.g[8] = 0#64 ∧ low t.g[24] = low g[21] := by
  simp (disch := decide) [block8_out,b8_g_61,b8_g_60,LogicalShift.Orr.operands,moveX,
    mov,read]
  <;> rfl

theorem consumed (len : Length (low g[21]).toNat) :
    (block7_out base g sp fl V).g[8] =
      BitVec.ofNat 64 (64 * ((low g[21]).toNat / 64)) := by
  simp (disch := decide) [block7_out, b7_g_58, IsaWitness.Release.Export.KitL1.logicalImmG, IsaWitness.Release.Export.KitL1.logicalOperandG,
    LogicalImm.width, read]
  generalize low g[21] = x at len ⊢
  have eq : BitVec.ofNat 32 x.toNat = x := by simp
  rcases len with h|h|h|h
  all_goals
    rw [← eq, h]
    decide +kernel

theorem saved (r : Fin 31) (lo : 19 ≤ r.val) (a : r.val ≠ 23) (b : r.val ≠ 24) :
    (block4_out base g sp fl V).g[r.val] = g[r.val] ∧
    (block5_out base g sp fl V).g[r.val] = g[r.val] ∧
    (block6_out base g sp fl V).g[r.val] = g[r.val] ∧
    (block7_out base g sp fl V).g[r.val] = g[r.val] ∧
    (block8_out base g sp fl V).g[r.val] = g[r.val] := by
  simp (disch := omega) [block4_out,b4_g_50,b4_g_49,block5_out,b5_g_52,b5_g_51,
    block6_out,b6_g_56,b6_g_55,b6_g_54,block7_out,b7_g_58,block8_out,b8_g_61,b8_g_60,
    LogicalShift.Orr.operands]

theorem beforeCall (r : Fin 31) (lo : 19 ≤ r.val) :
    (block5_out base g sp fl V).g[r.val] = g[r.val] := by
  simp (disch := omega) [block5_out,b5_g_52,b5_g_51,LogicalShift.Orr.operands]

theorem atTail : (block7_out base g sp fl V).g[24] = g[24] := by
  simp [block7_out,b7_g_58]

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Full
end
