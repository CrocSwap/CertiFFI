/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignInnerBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Cursor
public import CertiFFI.Card.Walk.Compare

/-! One generated iteration of the signing kernel's conditional copy. -/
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
  (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Walk.Bytes) (d : BitVec 8)

attribute [local simp] block12_out b12_g_117 b12_g_118 b12_g_119 b12_V_120 b12_g_121
  LogicalShift.And.operands

theorem lowByte_and (x y : BitVec 32) :
    lowByte (x &&& y) = lowByte x &&& lowByte y := by
  simp [lowByte, BitVec.extractLsb'_and]

@[local simp] theorem offset : LoadStore.StrbImmU.offset ⟨0#12,19#5,10#5⟩ = 0#64 := by decide +kernel
@[local simp] theorem size : LoadStore.StrbImmU.dsz ⟨0#12,19#5,10#5⟩ = 8 := rfl

theorem store :
    (block12_out base g sp fl V d).V =
      SHA.Copy.put V g[19] (d &&& lowByte (low g[9])) := by
  simp (disch := decide) [baseOf, read64, storeByte, andWord, read,
    lowByte_and, SHA.Copy.put]
  exact congrArg (fun x => Walk.patch V g[19] 1 (fun _ => x &&& lowByte (low g[9]))) (lowByte_load d)

private theorem read19 (pc : BitVec 64) :
    IsaWitness.Release.Export.KitL1.op64U 19#5 (snapRegs pc g sp 0#4) = g[19] := rfl

theorem cursors :
    let t := block12_out base g sp fl V d
    t.g[22] = g[22] + 1#64 ∧ t.g[19] = g[19] + 1#64 := by
  simp (disch := decide) [baseOf, read64, IsaWitness.Release.Export.KitL1.addSubImmU_val64,read19]
  exact ⟨rfl,rfl⟩

theorem counter (k : Nat) (count : (g[8].setWidth 32).toNat = k+1) :
    (block12_out base g sp fl V d).g[8] = BitVec.ofNat 64 k ∧
    condHolds 1#4 (b12_fl_117 base g sp fl V d) = (k != 0) := by
  have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,8,8,1,0⟩
    (snapRegs (pcAt base 116) g sp 0#4) k (by decide) rfl count
  constructor
  · simp
    exact h.1
  · unfold condHolds
    exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem preserved (r : Fin 31) (p : r.val ≠ 22) (q : r.val ≠ 19) (c : r.val ≠ 8)
    (tmp : r.val ≠ 10) :
    (block12_out base g sp fl V d).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem access {E : Env} {s₀ : State}
    (rd : ReadOK s₀ V g[22] 1 d) (wr : WriteOK E s₀ g[19] 1) :
    Block12Ok E s₀ base g sp fl V d := by
  constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask
end
