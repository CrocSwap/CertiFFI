/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitLoadVal
public import IsaWitness.Release.Export.KitLoadUFacts

/-!
# `Release.Export.KitLoadVal`: the loaded value of an unsigned-offset single load (D1999; kit L3.2)

`loadVal dsz regsz sg` of the read bytes, per destination width and signedness (reviewer-3 N1, N3):
the read value `v : BitVec (dbytes dsz * 8)` is the `dsz`-bit data when `dbytes dsz * 8 = dsz`
(`dbytes_std`: `dsz ∈ {8,16,32,64}`; `castWidth` is a panic default otherwise); X destinations
zero- or sign-extend to 64 bits; W destinations extend to 32 bits and zero the upper half.
-/

open IsaWitness.Release.Export.KitLoad (castWidth_same)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.KitLoad
set_option autoImplicit false

/-- `sign_extend` in plain `BitVec` terms (definitional). -/
theorem signExtend_eq {w : Nat} (x : BitVec w) (w' : Nat) :
    sign_extend x w' = BitVec.signExtend w' x := rfl

theorem dbytes_std : IsaWitness.Forms.Impl.LdstKit.dbytes 8 * 8 = 8 ∧
    IsaWitness.Forms.Impl.LdstKit.dbytes 16 * 8 = 16 ∧
    IsaWitness.Forms.Impl.LdstKit.dbytes 32 * 8 = 32 ∧
    IsaWitness.Forms.Impl.LdstKit.dbytes 64 * 8 = 64 := by decide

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

/-- W destination, signed (LDRSB/LDRSH into W): sign extension to 32 bits, upper half zero. -/
theorem loadVal_w_sx {dsz : Nat} (d : BitVec dsz) :
    IsaWitness.Forms.Impl.LdstKit.loadVal dsz 32 true d =
      BitVec.setWidth 64 (BitVec.signExtend 32 d) := by
  simp only [IsaWitness.Forms.Impl.LdstKit.loadVal, show (32 = 64) = False from by decide,
    ite_false, ite_true, castWidth_same, signExtend_eq,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq, BitVec.zeroExtend]

end CertiFFI.Card.Rules.Release.Export.KitLoad
end
