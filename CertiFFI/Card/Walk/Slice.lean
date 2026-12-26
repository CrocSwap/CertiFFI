/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg

/-! The low bits of an integer that the Arm model computes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Slice
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false

theorem low64 (n : Int) : integer_subrange n 63 0 = BitVec.ofInt 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 n)).toNat = (BitVec.ofInt 64 n).toNat
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

theorem low32 (n : Int) : integer_subrange n 31 0 = BitVec.ofInt 32 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 32 (BitVec.ofInt 33 n)).toNat = (BitVec.ofInt 32 n).toNat
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

end CertiFFI.Card.Walk.Slice
end
