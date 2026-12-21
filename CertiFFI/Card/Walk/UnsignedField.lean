/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem shiftRight (r : Nat) (reg : x.Rn = src) (hr : r < 64) (rot : x.immr.toNat = r)
    (mask : tm = KitL1.lowMask64 (64 - r)) (part : wm &&& tm = tm) :
    KitL1.bitfieldG false true x wm tm g = KitL1.rd64G src g >>> r := by
  unfold KitL1.bitfieldG
  rw [rot,reg,KitL1.lsr64 _ _ _ _ _ _ hr mask part,BitVec.setWidth_eq]
  rfl

theorem insertZero (lsb : Nat) (reg : x.Rn = src) (lo : 0 < lsb) (hi : lsb + 32 ≤ 64)
    (rot : x.immr.toNat = 64 - lsb) (part : wm &&& tm = wm)
    (mask : wm = KitL1.lowMask64 32 <<< lsb) :
    KitL1.bitfieldG false true x wm tm g =
      (low (KitL1.rd64G src g)).setWidth 64 <<< lsb := by
  unfold KitL1.bitfieldG
  rw [reg,BitVec.setWidth_eq]
  change Bitfield.result false false 0#64 (KitL1.rd64G src g) x.immr.toNat x.imms.toNat wm tm = _
  rw [KitL1.bfi64 _ _ _ _ _ _ _ _ lo (by decide : 0 < 32) hi rot part mask, mask,
    BitVec.zero_and, BitVec.zero_or]
  ext i hi'
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
  have lt : i - lsb < 64 := by omega
  simp [BitVec.getLsbD_eq_getElem lt, KitL1.getElem_lowMask64 _ _ (by decide : 32 ≤ 64) lt,
    low, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem zeroStore (v : Walk.Bytes) (a : BitVec 64) (u : Vector (BitVec 64) 31) :
    Walk.patch v a (IsaWitness.Forms.Impl.LdstKit.dbytes 8) (fun j =>
      (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes 8 * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData 8 31#5 (KitL1.onGpr u))).extractLsb' (8 * j) 8) =
    Walk.patch v a 1 (fun _ => 0#8) := by
  change Walk.patch v a 1 (fun j => (0#8).extractLsb' (8*j) 8) = _
  simp

end CertiFFI.Card.Walk.WordResult
end
