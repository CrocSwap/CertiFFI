/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopControl
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Walk.Lower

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
      (AddSubShift.result true true ⟨1,0,rm,0,rn,31⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).2 2 2 =
      BitVec.ofBool (g[rn.toNat] == g[rm.toNat]) := by
  change Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry
    (IsaWitness.Release.Export.KitL1.rd64G rn g) (~~~(IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) 1#1).2 2 2 = _
  rw [BitVec.shiftLeft_zero, IsaWitness.Release.Export.Walk.Counter.sub64, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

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

/-- On an ordered span the carry of a subtraction is exactly endpoint
equality. Both the entry comparison and the latch must establish the order. -/
theorem orderedCarry (a b : BitVec 64) (ordered : a.toNat ≤ b.toNat) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 1 1 =
      BitVec.ofBool (a == b) := by
  rcases Nat.lt_or_eq_of_le ordered with lt | eq
  · have ne : a ≠ b := by intro h; rw [h] at lt; exact Nat.lt_irrefl _ lt
    rw [beq_false_of_ne ne]
    exact (IsaWitness.Release.Export.Walk.Lower.subs a b lt).2
  · have same : a = b := BitVec.eq_of_toNat_eq eq
    subst b
    rw [beq_iff_eq.mpr (rfl : a = a), IsaWitness.ModelIface.KitL1BitsM.awc64_snd, IsaWitness.Release.Export.Walk.Lower.flagC]
    have carry : ((a + ~~~a + (1#1).setWidth 64).toNat : Int) ≠
        (a.toNat : Int) + (~~~a).toNat + (1#1).toNat := by
      have := a.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right carry]
    rfl

theorem cmpOrdered (g : Vector (BitVec 64) 31) (rm rn : BitVec 5)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31)
    (ordered : g[rn.toNat].toNat ≤ g[rm.toNat].toNat) :
    Sail.BitVec.extractLsb
      (AddSubShift.result true true ⟨1,0,rm,0,rn,31⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).2 1 1 =
      BitVec.ofBool (g[rn.toNat] == g[rm.toNat]) := by
  change Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry
    (IsaWitness.Release.Export.KitL1.rd64G rn g) (~~~(IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) 1#1).2 1 1 = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g rn hn, WordResult.read64 g rm hm]
  exact orderedCarry _ _ ordered

/-- CMP end, cursor sets HI precisely before the endpoint. The order
comes from the no-wrap span at the comparison, including the last visit. -/
theorem cmpHigher (g : Vector (BitVec 64) 31) (rm rn : BitVec 5)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31)
    (ordered : g[rm.toNat].toNat ≤ g[rn.toNat].toNat) :
    condHolds 8#4 (AddSubShift.result true true ⟨1,0,rm,0,rn,31⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).2 =
      !(g[rn.toNat] == g[rm.toNat]) := by
  change condHolds 8#4 (FlagValue.arithmetic true (IsaWitness.Release.Export.KitL1.rd64G rn g)
    (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g rn hn, WordResult.read64 g rm hm,
    FlagValue.hi64]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.lt_def, Bool.not_eq_true', beq_eq_false_iff_ne,
    Ne, ← BitVec.toNat_inj]
  omega

theorem lsOfHigher {fl : BitVec 4} {b : Bool} (high : condHolds 8#4 fl = !b) :
    condHolds 9#4 fl = b := by
  rw [FlagValue.ls, high, Bool.not_not]

theorem hsFlag {fl : BitVec 4} {b : Bool}
    (h : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofBool b) :
    condHolds 2#4 fl = b := by
  change (Sail.BitVec.extractLsb fl 1 1 == 1#1) = _
  rw [h]
  cases b <;> rfl

theorem loFlag {fl : BitVec 4} {b : Bool}
    (h : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofBool b) :
    condHolds 3#4 fl = !b := by
  change (!(Sail.BitVec.extractLsb fl 1 1 == 1#1)) = _
  rw [h]
  cases b <;> rfl

theorem cursorLe (p : BitVec 64) (size : Nat) {i n : Nat} (hi : i ≤ n)
    (lo : p.toNat + size * n ≤ 2^55) :
    (p + BitVec.ofNat 64 (size * i)).toNat ≤ (p + BitVec.ofNat 64 (size * n)).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := Nat.mul_le_mul_left size hi
  omega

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
