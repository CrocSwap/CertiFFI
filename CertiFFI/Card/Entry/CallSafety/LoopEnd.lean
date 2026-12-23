/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopControl
public import CertiFFI.Card.Entry.CallSafety.LoopScalar

/-! Relate a full-width register comparison to the next cursor index. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

theorem cmpZero (g : Vector (BitVec 64) 31) (rm rn : BitVec 5)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    Sail.BitVec.extractLsb
      (AddSubShift.result true true ⟨1,0,rm,0,rn,31⟩ (KitL1.onGpr g)).2 2 2 =
      BitVec.ofBool (g[rn.toNat] == g[rm.toNat]) := by
  change Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry
    (KitL1.rd64G rn g) (~~~(KitL1.rd64G rm g <<< (0 : Nat))) 1#1).2 2 2 = _
  rw [BitVec.shiftLeft_zero, Counter.sub64, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem eqFlag {fl : BitVec 4} {b : Bool}
    (h : Sail.BitVec.extractLsb fl 2 2 = BitVec.ofBool b) :
    condHolds 0#4 fl = b := by
  change (Sail.BitVec.extractLsb fl 2 2 == 1#1) = _
  rw [h]
  cases b <;> rfl

theorem neFlag {fl : BitVec 4} {b : Bool}
    (h : Sail.BitVec.extractLsb fl 2 2 = BitVec.ofBool b) :
    condHolds 1#4 fl = !b := by
  change (!(Sail.BitVec.extractLsb fl 2 2 == 1#1)) = _
  rw [h]
  cases b <;> rfl

theorem cursorEqSized (p : BitVec 64) (size : Nat) (hs : 0 < size)
    {i n : Nat} (hi : i ≤ n) (lo : p.toNat + size * n ≤ 2^55) :
    (p + BitVec.ofNat 64 (size * i) == p + BitVec.ofNat 64 (size * n)) = (i == n) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
  have := Nat.mul_le_mul_left size hi
  apply Nat.eq_of_mul_eq_mul_left hs
  omega

theorem cursorEq (p : BitVec 64) {i n : Nat} (hi : i ≤ n)
    (lo : p.toNat + 8 * n ≤ 2^55) :
    (p + BitVec.ofNat 64 (8 * i) == p + BitVec.ofNat 64 (8 * n)) = (i == n) :=
  cursorEqSized p 8 (by decide) hi lo

end CertiFFI.Card.Entry.CallSafety.Loop
end
