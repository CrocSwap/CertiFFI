/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Compare
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitValue

/-! The EQ arm of the length select is the 97-byte message. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000


def Call.length (c : Call) := if c.data.isSome then 129 else 97

namespace Length
variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

theorem choose (pc : BitVec 64) (f : BitVec 4) :
    IsaWitness.Release.Export.KitL1.selectU false false (Conditional.Csel.operands ⟨0,8,0,9,20⟩) (snapRegs pc g sp f) =
      (if Sail.BitVec.extractLsb f 2 2 == 1#1 then low g[9] else low g[8]).setWidth 64 := by
  change (if Sail.BitVec.extractLsb f 2 2 == 1#1 then low (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp f))[9]
    else low (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp f))[8]).setWidth 64 = _
  simp [IsaWitness.Release.Export.KitL1.gprVec,snapRegs]

theorem zero :
    (Sail.BitVec.extractLsb (b11_fl_48 base g sp fl V) 2 2 == 1#1) = (low g[20] == 0#32) := by
  unfold b11_fl_48
  rw [IsaWitness.Release.Export.Walk.Counter.subsImm32 _ _ (by decide)]
  change (BitVec.ofBool (low g[20] == 0#32) == 1#1) = _
  cases (low g[20] == 0#32) <;> rfl

theorem selected :
    low (b11_g_51 base g sp fl V)[20] = if low g[20] == 0#32 then 97#32 else 129#32 := by
  have wide (x : BitVec 32) (n : BitVec 16) :
      MoveWide.moveResult .MoveWideOp_Z 0#2 n x =
      MoveWide.moveResult .MoveWideOp_Z 0#2 n 0#32 := rfl
  unfold b11_g_51
  rw [choose,zero]
  simp (disch := decide) [Conditional.Csel.operands,low_widen,b11_g_50,b11_g_49,
    IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,wide]
  <;> split <;> rfl

end Length

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
