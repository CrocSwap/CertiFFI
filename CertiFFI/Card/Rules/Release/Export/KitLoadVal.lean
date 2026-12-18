/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadU

/-!
# `Release.Export.KitLoadVal`: the loaded value of an unsigned-offset single load (D1999; kit L3.2)

`loadVal dsz regsz sg` of the read bytes, per destination width and signedness (reviewer-3 N1, N3):
the read value `v : BitVec (dbytes dsz * 8)` is the `dsz`-bit data when `dbytes dsz * 8 = dsz`
(`dbytes_std`: `dsz ∈ {8,16,32,64}`; `castWidth` is a panic default otherwise); X destinations
zero- or sign-extend to 64 bits; W destinations extend to 32 bits and zero the upper half.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.KitLoad
set_option autoImplicit false

theorem castWidth_same {n : Nat} (x : BitVec n) : Sail.BitVec.castWidth (m := n) x = x := by
  simp

/-- `sign_extend` in plain `BitVec` terms (definitional). -/
theorem signExtend_eq {w : Nat} (x : BitVec w) (w' : Nat) :
    sign_extend x w' = BitVec.signExtend w' x := rfl

theorem castWidth_toNat {n m : Nat} (h : n = m) (x : BitVec n) :
    (Sail.BitVec.castWidth (m := m) x).toNat = x.toNat := by
  subst h; rw [castWidth_same]

/-- The read bytes as a `dsz`-bit value, when `dbytes dsz * 8 = dsz` (`dsz ∈ {8,16,32,64}`). -/
theorem loadData_toNat {dsz : Nat} (hd : IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8 = dsz)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)) :
    (Sail.BitVec.castWidth (m := dsz) v).toNat = v.toNat := castWidth_toNat hd v

theorem dbytes_std : IsaWitness.Forms.Impl.LdstKit.dbytes 8 * 8 = 8 ∧
    IsaWitness.Forms.Impl.LdstKit.dbytes 16 * 8 = 16 ∧
    IsaWitness.Forms.Impl.LdstKit.dbytes 32 * 8 = 32 ∧
    IsaWitness.Forms.Impl.LdstKit.dbytes 64 * 8 = 64 := by decide

/-- X destination, unsigned (LDR X: `dsz = 64`). -/
theorem loadVal_x_zx {dsz : Nat} (h : dsz ≤ 64) (d : BitVec dsz) :
    (IsaWitness.Forms.Impl.LdstKit.loadVal dsz 64 false d).toNat = d.toNat := by
  simp only [IsaWitness.Forms.Impl.LdstKit.loadVal, ite_true, Bool.false_eq_true, ite_false,
    castWidth_same, IsaWitness.ModelIface.SailEq.zeroExtend_eq, BitVec.zeroExtend,
    BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by omega) h))

/-- X destination, signed (LDRSB/LDRSH/LDRSW into X): sign extension to 64 bits. -/
theorem loadVal_x_sx {dsz : Nat} (d : BitVec dsz) :
    IsaWitness.Forms.Impl.LdstKit.loadVal dsz 64 true d = BitVec.signExtend 64 d := by
  simp only [IsaWitness.Forms.Impl.LdstKit.loadVal, ite_true, castWidth_same, signExtend_eq]

/-- W destination (any signedness): the upper 32 bits are zero (reviewer-3 N3). -/
theorem loadVal_w_upper {dsz : Nat} (sg : Bool) (d : BitVec dsz) :
    (IsaWitness.Forms.Impl.LdstKit.loadVal dsz 32 sg d).toNat < 2 ^ 32 := by
  simp only [IsaWitness.Forms.Impl.LdstKit.loadVal, show (32 = 64) = False from by decide,
    ite_false, IsaWitness.ModelIface.SailEq.zeroExtend_eq, BitVec.zeroExtend,
    BitVec.toNat_setWidth, castWidth_same]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact BitVec.isLt _

/-- W destination, unsigned (LDR W, LDRB, LDRH): zero extension. -/
theorem loadVal_w_zx {dsz : Nat} (h : dsz ≤ 32) (d : BitVec dsz) :
    (IsaWitness.Forms.Impl.LdstKit.loadVal dsz 32 false d).toNat = d.toNat := by
  have hd : d.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by omega) h)
  simp only [IsaWitness.Forms.Impl.LdstKit.loadVal, show (32 = 64) = False from by decide,
    ite_false, Bool.false_eq_true, IsaWitness.ModelIface.SailEq.zeroExtend_eq, BitVec.zeroExtend,
    BitVec.toNat_setWidth, castWidth_same]
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega)]

/-- W destination, signed (LDRSB/LDRSH into W): sign extension to 32 bits, upper half zero. -/
theorem loadVal_w_sx {dsz : Nat} (d : BitVec dsz) :
    IsaWitness.Forms.Impl.LdstKit.loadVal dsz 32 true d =
      BitVec.setWidth 64 (BitVec.signExtend 32 d) := by
  simp only [IsaWitness.Forms.Impl.LdstKit.loadVal, show (32 = 64) = False from by decide,
    ite_false, ite_true, castWidth_same, signExtend_eq,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq, BitVec.zeroExtend]

end CertiFFI.Card.Rules.Release.Export.KitLoad
end
