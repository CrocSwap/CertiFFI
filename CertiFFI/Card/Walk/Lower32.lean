/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Lower
public import IsaWitness.Release.Export.KitL1Cond

/-! Flags of a 32-bit `SUBS`/`CMP` instruction (`AddWithCarry x (~~~y) 1#1` at 32 bits) and the
unsigned/signed branch conditions (`B.LS`, `B.HI`, `B.LT`, `B.GE`) that read them. -/
open IsaWitness.Release.Export.Walk.Lower (bit1 flagC flagZ)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Walk.Lower
set_option autoImplicit false

private theorem castWidth_toNat32 {n m : Nat} (x : BitVec n) (h : n = m) :
    (Sail.BitVec.castWidth (m := m) x).toNat = x.toNat := by
  subst h; simp

private theorem awc32_fst (x y : BitVec 32) (c : BitVec 1) :
    (ArmFull.Functions.AddWithCarry x y c).1 = x + y + c.setWidth 32 := by
  simp only [ArmFull.Functions.AddWithCarry, ArmFull.Functions.integer_subrange,
    Sail.get_slice_int, Sail.BitVec.length]
  apply BitVec.eq_of_toNat_eq
  rw [castWidth_toNat32 _ (by decide), castWidth_toNat32 _ (by decide)]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_setWidth,
    Int.toNatChecked]
  simp (config := { decide := true })
  omega

private theorem awc32_snd_local (x y : BitVec 32) (c : BitVec 1) :
    (ArmFull.Functions.AddWithCarry x y c).2 =
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (x + y + c.setWidth 32) 31]) +++
        (if ArmFull.Functions.IsZero (x + y + c.setWidth 32) then 1#1 else 0#1) +++
        (if ((x + y + c.setWidth 32).toNat : Int) = (x.toNat : Int) + y.toNat + c.toNat then 0#1
          else 1#1) +++
        (if (x + y + c.setWidth 32).toInt = x.toInt + y.toInt + c.toNat then 0#1 else 1#1) := by
  have h := awc32_fst x y c
  simp only [ArmFull.Functions.AddWithCarry] at h ⊢
  rw [h]
  simp only [beq_iff_eq]
  rfl

theorem flagN (n z c v : BitVec 1) : Sail.BitVec.extractLsb (n +++ z +++ c +++ v) 3 3 = n := by
  rcases bit1 n with rfl | rfl <;> rcases bit1 z with rfl | rfl <;>
    rcases bit1 c with rfl | rfl <;> rcases bit1 v with rfl | rfl <;> decide

theorem flagV (n z c v : BitVec 1) : Sail.BitVec.extractLsb (n +++ z +++ c +++ v) 0 0 = v := by
  rcases bit1 n with rfl | rfl <;> rcases bit1 z with rfl | rfl <;>
    rcases bit1 c with rfl | rfl <;> rcases bit1 v with rfl | rfl <;> decide

/-- 32-bit `SUBS x, y` with `x < y` unsigned: not zero, and no carry out. -/
theorem subs32Lower (x y : BitVec 32) (h : x.toNat < y.toNat) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 2 2 = 0#1 ∧
      Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 1 1 = 0#1 := by
  rw [awc32_snd_local, flagC, flagZ]
  have hy := y.isLt
  constructor
  · have nz : ArmFull.Functions.IsZero (x + ~~~y + (1#1).setWidth 32) = false := by
      change (x + ~~~y + (1#1).setWidth 32 == 0#32) = false
      exact beq_false_of_ne (by intro c; bv_omega)
    rw [nz]
    rfl
  · have e : ((x + ~~~y + (1#1).setWidth 32).toNat : Int) = (x.toNat : Int) + (~~~y).toNat +
        (1#1).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_left e]

/-- 32-bit `SUBS x, y` with `y < x` unsigned: not zero, and carry out. -/
theorem subs32Higher (x y : BitVec 32) (h : y.toNat < x.toNat) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 2 2 = 0#1 ∧
      Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 1 1 = 1#1 := by
  rw [awc32_snd_local, flagC, flagZ]
  have hx := x.isLt
  constructor
  · have nz : ArmFull.Functions.IsZero (x + ~~~y + (1#1).setWidth 32) = false := by
      change (x + ~~~y + (1#1).setWidth 32 == 0#32) = false
      exact beq_false_of_ne (by intro c; bv_omega)
    rw [nz]
    rfl
  · have ne : ((x + ~~~y + (1#1).setWidth 32).toNat : Int) ≠ (x.toNat : Int) + (~~~y).toNat +
        (1#1).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right ne]

/-- 32-bit `SUBS x, x`: zero and carry out. -/
theorem subs32Same (x : BitVec 32) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~x) 1#1).2 2 2 = 1#1 ∧
      Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~x) 1#1).2 1 1 = 1#1 := by
  rw [awc32_snd_local, flagC, flagZ]
  have hx := x.isLt
  constructor
  · have z : ArmFull.Functions.IsZero (x + ~~~x + (1#1).setWidth 32) = true := by
      change (x + ~~~x + (1#1).setWidth 32 == 0#32) = true
      exact beq_iff_eq.mpr (by bv_omega)
    rw [z]
    rfl
  · have ne : ((x + ~~~x + (1#1).setWidth 32).toNat : Int) ≠ (x.toNat : Int) + (~~~x).toNat +
        (1#1).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right ne]

/-- 32-bit `SUBS x, y` with `x ≠ y`: not zero. -/
theorem subs32Ne (x y : BitVec 32) (h : x ≠ y) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 2 2 = 0#1 := by
  rw [awc32_snd_local, flagZ]
  have nz : ArmFull.Functions.IsZero (x + ~~~y + (1#1).setWidth 32) = false := by
    change (x + ~~~y + (1#1).setWidth 32 == 0#32) = false
    exact beq_false_of_ne (by intro c; apply h; bv_omega)
  rw [nz]
  rfl

/-- `B.LS` holds when `C = 0 ∨ Z = 1`. -/
theorem lsTaken (p : ProcState) (h : p.C = 0#1 ∨ p.Z = 1#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 p = true := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
  rcases h with hc | hz
  · rw [hc]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide
  · rw [hz]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.C with hc | hc <;>
      rcases bit1 p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

/-- `B.LS` does not hold when `C = 1 ∧ Z = 0`. -/
theorem lsFall (p : ProcState) (hc : p.C = 1#1) (hz : p.Z = 0#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 p = false := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv, hc, hz]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.V with hv | hv <;> rw [hn, hv] <;> decide

/-- `B.HI` holds when `C = 1 ∧ Z = 0`. -/
theorem hiTaken (p : ProcState) (hc : p.C = 1#1) (hz : p.Z = 0#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 8#4 p = true := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv, hc, hz]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.V with hv | hv <;> rw [hn, hv] <;> decide

/-- `B.HI` does not hold when `C = 0 ∨ Z = 1`. -/
theorem hiFall (p : ProcState) (h : p.C = 0#1 ∨ p.Z = 1#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 8#4 p = false := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
  rcases h with hc | hz
  · rw [hc]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide
  · rw [hz]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.C with hc | hc <;>
      rcases bit1 p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

/-- `B.LT` holds when `N ≠ V`. -/
theorem ltTaken (p : ProcState) (h : p.N ≠ p.V) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 11#4 p = true := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
    rcases bit1 p.C with hc | hc <;> rcases bit1 p.V with hv | hv
  all_goals (simp_all; try decide)

/-- `B.LT` does not hold when `N = V`. -/
theorem ltFall (p : ProcState) (h : p.N = p.V) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 11#4 p = false := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv, h]
  rcases bit1 p.Z with hz | hz <;> rcases bit1 p.C with hc | hc <;>
    rcases bit1 p.V with hv | hv <;> rw [hz, hc, hv] <;> decide

/-- `B.GE` holds when `N = V`. -/
theorem geTaken (p : ProcState) (h : p.N = p.V) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 10#4 p = true := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv, h]
  rcases bit1 p.Z with hz | hz <;> rcases bit1 p.C with hc | hc <;>
    rcases bit1 p.V with hv | hv <;> rw [hz, hc, hv] <;> decide

/-- `B.GE` does not hold when `N ≠ V`. -/
theorem geFall (p : ProcState) (h : p.N ≠ p.V) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 10#4 p = false := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
    rcases bit1 p.C with hc | hc <;> rcases bit1 p.V with hv | hv
  all_goals (simp_all; try decide)

end CertiFFI.Card.Walk.Lower
end
