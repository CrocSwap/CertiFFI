/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Bits

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model

/-- Recover NZCV from the 32-bit sum and the two unbounded sums. -/
theorem awc32_flags (x y : BitVec 32) (c : BitVec 1) :
    (AddWithCarry x y c).2 =
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (x + y + c.setWidth 32) 31]) +++
        (if IsZero (x + y + c.setWidth 32) then 1#1 else 0#1) +++
        (if ((x + y + c.setWidth 32).toNat : Int) = (x.toNat : Int) + y.toNat + c.toNat then 0#1
          else 1#1) +++
        (if (x + y + c.setWidth 32).toInt = x.toInt + y.toInt + c.toNat then 0#1 else 1#1) := by
  have h := IsaWitness.ModelIface.KitL1BitsM.awc32 x y c
  simp only [AddWithCarry, ArmFull.Functions.AddWithCarry] at h ⊢
  rw [h]
  simp only [beq_iff_eq]
  rfl

end CertiFFI.Card.Rules.Release.Export.KitL1
