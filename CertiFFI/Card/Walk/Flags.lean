/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.Flags
public import IsaWitness.Release.Export.KitL1Flags32

open IsaWitness.Release.Export.Walk (nbit32)
public section
namespace CertiFFI.Card.Walk
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Unsigned comparison of two nonnegative signed words, with the left
operand strictly smaller. The result is negative without signed overflow. -/
theorem sub32_negative {x y : BitVec 32} (lt : x.toNat < y.toNat) (lo : y.toNat < 2^31) :
    (AddWithCarry x (~~~y) 1#1).2 = 8#4 := by
  have sub : x + ~~~y + (1#1).setWidth 32 = x - y := by bv_omega
  have val : (x-y).toNat = 2^32 - y.toNat + x.toNat := by
    rw [BitVec.toNat_sub,Nat.mod_eq_of_lt (by omega)]
  have nz : IsZero (x-y) = false := by
    change (x-y == 0#32) = false
    exact beq_false_of_ne (by intro e; rw [e,BitVec.toNat_ofNat] at val; omega)
  have sign : (x-y).msb = true := by
    rw [BitVec.msb_eq_decide,val]
    exact decide_eq_true (by omega)
  have carry : ((x-y).toNat : Int) = (x.toNat : Int) + (~~~y).toNat + (1#1).toNat := by
    rw [val,BitVec.toNat_not,BitVec.toNat_ofNat]
    omega
  have valid : (x-y).toInt = x.toInt + (~~~y).toInt + (1#1).toNat := by
    have sx : x.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
    have sy : (~~~y).msb = true := by
      rw [BitVec.msb_eq_decide,BitVec.toNat_not]
      exact decide_eq_true (by omega)
    rw [BitVec.toInt_eq_msb_cond,sign,BitVec.toInt_eq_toNat_of_msb sx,
      BitVec.toInt_eq_msb_cond,sy,BitVec.toNat_not,val,BitVec.toNat_ofNat]
    simp only [↓reduceIte]
    omega
  rw [IsaWitness.Release.Export.KitL1.awc32_flags,sub,nbit32,sign,nz,ite_eq_left carry,ite_eq_left valid]
  rfl

end CertiFFI.Card.Walk
end
