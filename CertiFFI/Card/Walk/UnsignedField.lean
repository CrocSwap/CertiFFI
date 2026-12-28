/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkUnsignedField
public import CertiFFI.Card.Rules.Release.Export.KitL1BitfieldVal
public import CertiFFI.Card.Walk.WordResult

/-! Project unsigned bitfield operations on a general register file. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

variable (g : Vector (BitVec 64) 31) (x : MaskImmediate.Fields)
  (wm tm : BitVec 64) (src : BitVec 5)

theorem low_zeroExtend (x : BitVec 32) : low (Sail.BitVec.zeroExtend x 64) = x :=
  low_widen x

theorem insertZero (lsb : Nat) (reg : x.Rn = src) (lo : 0 < lsb) (hi : lsb + 32 ≤ 64)
    (rot : x.immr.toNat = 64 - lsb) (part : wm &&& tm = wm)
    (mask : wm = IsaWitness.Release.Export.KitL1.lowMask64 32 <<< lsb) :
    IsaWitness.Release.Export.KitL1.bitfieldG false true x wm tm g =
      (low (IsaWitness.Release.Export.KitL1.rd64G src g)).setWidth 64 <<< lsb := by
  unfold IsaWitness.Release.Export.KitL1.bitfieldG
  rw [reg,BitVec.setWidth_eq]
  change Bitfield.result false false 0#64 (IsaWitness.Release.Export.KitL1.rd64G src g) x.immr.toNat x.imms.toNat wm tm = _
  rw [IsaWitness.Release.Export.KitL1.bfi64 _ _ _ _ _ _ _ _ lo (by decide : 0 < 32) hi rot part mask, mask,
    BitVec.zero_and, BitVec.zero_or]
  ext i hi'
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
  have lt : i - lsb < 64 := by omega
  simp [BitVec.getLsbD_eq_getElem lt, IsaWitness.Release.Export.KitL1.getElem_lowMask64 _ _ (by decide : 32 ≤ 64) lt,
    low, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem zeroStore (v : Walk.Bytes) (a : BitVec 64) (u : Vector (BitVec 64) 31) :
    Walk.patch v a (IsaWitness.Forms.Impl.LdstKit.dbytes 8) (fun j =>
      (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes 8 * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData 8 31#5 (IsaWitness.Release.Export.KitL1.onGpr u))).extractLsb' (8 * j) 8) =
    Walk.patch v a 1 (fun _ => 0#8) := by
  change Walk.patch v a 1 (fun j => (0#8).extractLsb' (8*j) 8) = _
  simp

end CertiFFI.Card.Walk.WordResult
end
