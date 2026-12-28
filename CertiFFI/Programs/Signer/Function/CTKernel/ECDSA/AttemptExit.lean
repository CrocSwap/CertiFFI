/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptSerialize
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Write the recovery byte and restore all twelve saved registers before RET. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t : StateSnap} {base : BitVec 64}

def exitSnap (base : BitVec 64) (v t : StateSnap) :=
  block20_out base t.g t.sp t.fl t.V v.g[22] v.g[21] v.g[24] v.g[23] v.g[20] v.g[19]
    v.g[26] v.g[25] v.g[28] v.g[27] v.g[29] v.g[30]

attribute [local simp] exitSnap block20_out b20_g_110 b20_g_111 b20_g_112 b20_g_113
  b20_g_115 b20_g_116 b20_g_117 b20_g_118 LogicalShift.And.operands

theorem exitRegs (base : BitVec 64) (v t : StateSnap) (i : Fin 31) (lo : 19 ≤ i.val) :
    (exitSnap base v t).g[i.val] = v.g[i.val] := by
  have split : i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨
      i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨
      i.val = 28 ∨ i.val = 29 ∨ i.val = 30 := by omega
  rcases split with e|e|e|e|e|e|e|e|e|e|e|e <;> simp [e] <;> rfl

theorem exitSP (h : t.sp = v.sp - 496#64) : (exitSnap base v t).sp = v.sp := by
  simp [b20_sp_119,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  change t.sp + 496#64 = v.sp
  rw [h]
  bv_omega

private theorem and32 (g : Vector (BitVec 64) 31) :
    (LogicalShift.result .LogicalOp_AND false ⟨0#1,8#5,22#5,20#5,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      ((g[22].setWidth 32) &&& (g[20].setWidth 32)).setWidth 64 := by
  change ((g[22].setWidth 32) &&& ((g[20].setWidth 32) <<< (0 : Nat))).setWidth 64 = _
  rw [BitVec.shiftLeft_zero]

private theorem two (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 8#5
      ((LogicalImm.masks (⟨0#1,0#1,0#6,1#6,8#5,8#5⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 =
      (g[8].setWidth 2).setWidth 64 := by
  have hm : (fun a : BitVec 32 => a) ((LogicalImm.masks
    (⟨0#1,0#1,0#6,1#6,8#5,8#5⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 = 3#32 := by decide +kernel
  dsimp only at hm
  rw [hm]
  change (g[8].setWidth 32 &&& 3#32).setWidth 64 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ofNat]
  rw [show 3 % 2^32 = 2^2-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem exitMem (base : BitVec 64) (v t : StateSnap) :
    (exitSnap base v t).V = writeByte t.V (t.g[19] + 65#64)
      ((t.g[22].setWidth 2 &&& t.g[20].setWidth 2).setWidth 8) := by
  unfold exitSnap block20_out
  dsimp only
  unfold b20_V_114
  rw [outputBytePatch 65 (by decide)]
  simp (disch := decide) [baseOf,two,and32,read64,
    show LoadStore.StrbImmU.offset ⟨65#12,19#5,8#5⟩ = 65#64 by decide +kernel]

theorem exitRun (im : Code E base) (saved : Saves s t.V t.sp v.g)
    (spEq : t.sp = v.sp - 496#64) (out : t.g[19] = v.g[0]) (ok : stackOK t.sp 31#5)
    (sep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j))
    (wr : WriteOK E s (v.g[0] + 65#64) 1) :
    Contract E (pcAt base 109) (pcAt base 119) (atSnap s t) (atSnap s (exitSnap base v t)) := by
  have same (i : Nat) (fit : i+16 ≤ 496) :
      V.Same t.V (exitSnap base v t).V (t.sp + BitVec.ofNat 64 i) 16 := by
    rw [exitMem,out]
    exact outsideWrite (off := 65) (len := 1) sep spEq fit (by decide)
  apply block20 E im.good im.det s base t.g t.sp t.fl t.V v.g[22] v.g[21] v.g[24] v.g[23]
    v.g[20] v.g[19] v.g[26] v.g[25] v.g[28] v.g[27] v.g[29] v.g[30] im.code
  constructor <;> try simp (disch := decide) [baseOf,read64,out]
  · exact saved.at464
  · exact ok
  · exact saved.at448
  · exact ok
  · exact wr
  · exact V.transfer saved.at480 (same 480 (by decide))
  · exact ok
  · exact V.transfer saved.at432 (same 432 (by decide))
  · exact ok
  · exact V.transfer saved.at416 (same 416 (by decide))
  · exact ok
  · exact V.transfer saved.at400 (same 400 (by decide))
  · exact ok

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
