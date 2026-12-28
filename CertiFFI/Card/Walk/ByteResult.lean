/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.WordResult

/-! Normalize byte transfers via the low byte of a 32-bit data result. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl
set_option autoImplicit false

def lowByte (x : BitVec 32) := x.extractLsb' 0 8

theorem lowByte_xor (x y : BitVec 32) :
    lowByte (x ^^^ y) = lowByte x ^^^ lowByte y := by
  ext i hi
  simp [lowByte, BitVec.getLsbD_xor]

theorem lowByte_load (x : BitVec 8) :
    lowByte (low (LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth x))) = x := by
  apply BitVec.eq_of_toNat_eq
  change (LdstKit.loadVal 8 32 false x).toNat % 2^32 % 2^8 = x.toNat
  rw [IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by decide)]
  have := x.isLt
  omega

theorem patch_one (v : Bytes) (a : BitVec 64) (f : Nat → BitVec 8) :
    patch v a 1 f = patch v a 1 (fun _ => f 0) := by
  funext q
  unfold patch
  split
  · rw [show (q-a).toNat = 0 by omega]
  · rfl

theorem storeByte (v : Bytes) (a : BitVec 64) (g : Vector (BitVec 64) 31) (r : BitVec 5)
    (hr : r.toNat < 31) :
    patch v a (LdstKit.dbytes 8) (fun j =>
      (Sail.BitVec.castWidth (m := LdstKit.dbytes 8 * 8)
        (LdstKit.storeData 8 r (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8) =
    patch v a 1 (fun _ => lowByte (low g[r.toNat])) := by
  have data : LdstKit.storeData 8 r (IsaWitness.Release.Export.KitL1.onGpr g) = lowByte (low g[r.toNat]) := by
    simp only [LdstKit.storeData, Nat.ne_of_lt hr, ↓reduceIte, IsaWitness.Release.Export.KitL1.onGpr,
      Vector.getElem?_eq_getElem hr, Option.getD_some]
    change g[r.toNat].extractLsb' 0 8 = _
    apply BitVec.eq_of_toNat_eq
    change g[r.toNat].toNat % 256 = g[r.toNat].toNat % 2^32 % 256
    omega
  rw [data]
  exact (patch_one v a (fun j => (lowByte (low g[r.toNat])).extractLsb' (8 * j) 8)).trans (by
    simp)

end CertiFFI.Card.Walk.WordResult
end
