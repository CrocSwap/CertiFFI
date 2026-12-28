/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtRfc6979InitBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
public import CertiFFI.Card.Walk.UnsignedField
public import CertiFFI.Card.Walk.ByteResult
public import CertiFFI.Card.Walk.Compare

/-! One iteration initializes one byte of each RFC6979 state half. -/
open IsaWitness.Release.Export.Walk.WordResult (add64)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init.Fill
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

attribute [local simp] b7_g_32 b7_g_33 b8_g_34 b8_g_35 b8_g_36 block7_out block8_out

theorem setup :
    let t := block7_out base g sp fl V
    t.g[8] = 0#64 ∧ t.g[9] = 1#64 := by
  have movz (x : BitVec 32) :
      MoveWide.moveResult .MoveWideOp_Z 0#2 1#16 x =
      MoveWide.moveResult .MoveWideOp_Z 0#2 1#16 0#32 := rfl
  have zr (r : Vector (BitVec 64) 31) :
      (LogicalShift.result .LogicalOp_ORR false ⟨1#1,8#5,31#5,31#5,0#2,0#6⟩
        (IsaWitness.Release.Export.KitL1.onGpr r)).1 = 0#64 := by
    change (0#64 ||| (0#64 <<< (0 : Nat))) = _
    rfl
  simp (disch := decide) [LogicalShift.Orr.operands,zr,IsaWitness.Release.Export.KitL1.moveWideG,read,movz]
  <;> decide +kernel

theorem nextIndex : (b8_g_35 base g sp fl V)[8] = g[8] + 1#64 := by
  have get (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 8#5 (snapRegs (pcAt base 34) r sp 0#4) = r[8] := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get]
  <;> rfl

theorem index :
    let t := block8_out base g sp fl V
    t.g[8] = g[8] + 1#64 ∧ t.g[9] = g[9] := by
  simp [-b8_g_35,nextIndex]
  <;> simp

theorem saved (i : Fin 31) (lo : 19 ≤ i.val) :
    (block7_out base g sp fl V).g[i.val] = g[i.val] ∧
    (block8_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega) [LogicalShift.Orr.operands]

theorem branch (k : Nat) (off : g[8].toNat + 1 + k = 32) :
    condHolds 1#4 (b8_fl_36 base g sp fl V) = (k != 0) := by
  unfold condHolds
  apply IsaWitness.Release.Export.Walk.Counter.branch_ne _ k
  apply IsaWitness.Release.Export.Walk.Counter.compareEnd ⟨1,31,8,32,0⟩
    (snapRegs (pcAt base 35) (b8_g_35 base g sp fl V) sp 0#4)
    32 1 k rfl rfl _ (by decide)
  change (b8_g_35 base g sp fl V)[8].toNat + 1 * k = 32
  rw [nextIndex,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem access {E : Env} {s₀ : State}
    (v : WriteOK E s₀ (g[19] + g[8]) 1)
    (k : WriteOK E s₀ (g[19] + g[8] + 32#64) 1) :
    Block8Ok E s₀ base g sp fl V := by
  constructor <;> simp (disch := decide) [baseOf,add64,read64]
  · change WriteOK E s₀ (g[19] + g[8] + 0#64) 1
    simpa using v
  · exact k

theorem stores (one : g[9] = 1#64) :
    (block8_out base g sp fl V).V =
      Copy.put (Copy.put V (g[19] + g[8]) 1#8) (g[19] + g[8] + 32#64) 0#8 := by
  let r := b8_g_36 base g sp fl V
  have a : b8_V_37 base g sp fl V =
      Walk.patch V (baseOf r sp 10#5 + LoadStore.StrbImmU.offset ⟨0#12,10#5,9#5⟩)
        1 (fun _ => lowByte (low r[9])) := storeByte V _ r 9#5 (by decide)
  have b : b8_V_38 base g sp fl V =
      Walk.patch (b8_V_37 base g sp fl V)
        (baseOf r sp 10#5 + LoadStore.StrbImmU.offset ⟨32#12,10#5,31#5⟩)
        1 (fun _ => 0#8) := zeroStore _ _ r
  have off : LoadStore.StrbImmU.offset ⟨0#12,10#5,9#5⟩ = 0#64 := by decide +kernel
  simp (disch := decide) [a,b,r,baseOf,add64,read64,off,one,Copy.put]
  <;> rfl

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init.Fill
end
