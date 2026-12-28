/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptMasked
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Track the two recovery bits through BFM and EOR. -/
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

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open EC FE CertiFFI.Math.WeierstrassJac
open V (Curve TableView Effect Affine encoded transfer)

variable {d k m : Octets} {i n : Nat} {a : GeVal}

open V (put putPair offPair outside afterLow band)

variable (base : BitVec 64) (t : StateSnap) (y : BitVec 32) (r x : Limbs4)

attribute [local simp] b18_g_77 b18_g_78 b18_g_79 b18_g_80 b18_g_81 b18_g_82 b18_g_83 b18_g_84 b18_g_85 b18_g_86 b18_g_87 b18_g_88 b18_g_89 b18_g_90 b18_g_91 b18_g_94 b18_g_95 b18_g_96 b18_g_98 b18_g_99 b18_g_100 b18_g_101 b18_g_103 b18_g_104
  LogicalShift.And.operands LogicalShift.Eor.operands

private theorem insertBits (g : Vector (BitVec 64) 31) :
    (IsaWitness.Release.Export.KitL1.bitfieldG false false (⟨0#1, 0#1, 31#6, 30#6, 20#5, 11#5⟩ : MaskImmediate.Fields) ((Bitfield.masks (⟨0#1, 0#1, 31#6, 30#6, 20#5, 11#5⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 ((Bitfield.masks (⟨0#1, 0#1, 31#6, 30#6, 20#5, 11#5⟩ : MaskImmediate.Fields)).get (by decide +kernel)).2 g).setWidth 2 =
      (g[20].setWidth 1 +++ g[11].setWidth 1) := by
  have hm : (fun z : BitVec 32 × BitVec 32 => z) ((Bitfield.masks (⟨0#1, 0#1, 31#6, 30#6, 20#5, 11#5⟩ : MaskImmediate.Fields)).get (by decide +kernel)) = (4294967294#32,4294967295#32) := by decide +kernel
  dsimp only at hm
  rw [hm]
  change (((Bitfield.result false false (g[11].setWidth 32) (g[20].setWidth 32)
    31 30 4294967294#32 4294967295#32).setWidth 64).setWidth 2) = _
  have rot (a : BitVec 32) : ArmFull.Functions.ROR a 31 = (a >>> 31 ||| a <<< 1) := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_append]
  have cases : j = 0 ∨ j = 1 := by omega
  rcases cases with rfl | rfl <;> simp [Bitfield.result, rot]

private theorem eor (g : Vector (BitVec 64) 31) :
    (LogicalShift.result .LogicalOp_EOR false ⟨0#1,20#5,11#5,21#5,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      ((g[11].setWidth 32) ^^^ (g[21].setWidth 32)).setWidth 64 := by
  change ((g[11].setWidth 32) ^^^ ((g[21].setWidth 32) <<< (0 : Nat))).setWidth 64 = _
  rw [BitVec.shiftLeft_zero]

private theorem loadY (z : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz ⟨0#1,16#12,31#5,11#5⟩) * 8)) :
    IsaWitness.Forms.Impl.LdstKit.loadVal (LoadStore.LdrImmU.dsz ⟨0#1,16#12,31#5,11#5⟩)
      (LoadStore.LdrImmU.regsz ⟨0#1,16#12,31#5,11#5⟩) false (Sail.BitVec.castWidth z) =
      z.setWidth 64 := by rfl

private theorem rawBits (y : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz ⟨0#1,16#12,31#5,11#5⟩) * 8)) :
    (block18_out base t.g t.sp t.fl t.V y r.d0 r.d1 r.d2 r.d3 x.d0 x.d1 x.d2 x.d3).g[20].setWidth 2 =
      (t.g[20].setWidth 1 +++ y.setWidth 1) ^^^ t.g[21].setWidth 2 := by
  simp (disch := decide) [block18_out,eor]
  rw [insertBits]
  simp [loadY]

theorem recoveryBits :
    (masked base t y r x).g[20].setWidth 2 =
      (t.g[20].setWidth 1 +++ y.setWidth 1) ^^^ t.g[21].setWidth 2 :=
  rawBits base t r x y

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
