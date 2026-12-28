/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextOutput

/-! Publish retry = true and restore the original caller registers. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next.Exit
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979NextBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (r : Vector (BitVec 64) 31)

def out := block8_out base g sp fl V r[29] r[30] r[20] r[19] r[21]

attribute [local simp] b8_g_39 b8_g_40 b8_g_42 b8_g_43

theorem restored (saved : ∀ i : Fin 31, 22 ≤ i.val → i.val < 29 → g[i.val] = r[i.val])
    (i : Fin 31) (lo : 19 ≤ i.val) : (out base g sp fl V r).g[i.val] = r[i.val] := by
  by_cases mid : 22 ≤ i.val ∧ i.val < 29
  · simp (disch := omega) [out,block8_out,saved i mid.1 mid.2]
  have split : i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 29 ∨ i.val = 30 := by omega
  rcases split with h|h|h|h|h <;> simp [out,block8_out,h]
  <;> rfl

theorem stack : (out base g sp fl V r).sp = sp + 96#64 := by
  simp [out,block8_out,b8_sp_44,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  <;> rfl

theorem flag :
    b8_V_41 base g sp fl V r[29] r[30] r[20] r[19] r[21] = Retry.setFlag V g[19] true := by
  let x := b8_g_40 base g sp fl V r[29] r[30] r[20] r[19] r[21]
  have store : b8_V_41 base g sp fl V r[29] r[30] r[20] r[19] r[21] =
      Walk.patch V (x[19] + 64#64) 4 (fun i => (low x[8]).extractLsb' (8 * i) 8) := rfl
  have movz (v : BitVec 32) :
      MoveWide.moveResult .MoveWideOp_Z 0#2 1#16 v =
      MoveWide.moveResult .MoveWideOp_Z 0#2 1#16 0#32 := rfl
  rw [store]
  simp (disch := decide) [x,IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,movz,Retry.setFlag]
  <;> rfl

theorem away (q : BitVec 64) (far : 4 ≤ (q - (g[19] + 64#64)).toNat) :
    (out base g sp fl V r).V q = V q := by
  unfold out block8_out
  dsimp only
  rw [flag]
  exact ite_eq_right (Nat.not_lt.mpr far)

theorem access {E : Env} {s₀ : State} (ok : Slots E s₀ sp) (saved : Saved s₀ V sp r)
    (write : WriteOK E s₀ (g[19] + 64#64) 4)
    (align : Mem.Store.isAligned (g[19] + 64#64) 4 = true)
    (sep : ∀ i, i < 96 → 4 ≤ (sp + BitVec.ofNat 64 i - (g[19] + 64#64)).toNat) :
    Block8Ok E s₀ base g sp fl V r[29] r[30] r[20] r[19] r[21] := by
  have after : Saved s₀ (b8_V_41 base g sp fl V r[29] r[30] r[20] r[19] r[21]) sp r := by
    apply saved.transfer
    intro i _ hi
    exact away base g sp fl V r _ (sep i hi)
  constructor <;> try simp (disch := decide) [baseOf,read64]
  · exact saved.pair29
  · exact ok.stack
  · exact write
  · exact align
  · exact after.pair20
  · exact ok.stack
  · exact after.reg21
  · exact ok.align
  · exact ok.stack

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next.Exit
end
