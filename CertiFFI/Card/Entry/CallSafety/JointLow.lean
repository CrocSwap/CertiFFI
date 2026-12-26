/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointBranch

/-! A callee's result of n bits says nothing about the higher bits of the register. An instruction that
takes the wide register and masks it reads only known bits when the mask reaches no further: `tst x0, #1`, `and w0, w0, #255`, `ubfx x0, x0, #4, #2`. -/
@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Joint

/-- The known bits of a register, with zeros above. -/
abbrev knownBits (n : Nat) (y : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth n y)

/-- The mask `m`, after a rotation of w bits by k, reads only the lowest n bits. -/
def reads (w n k : Nat) (m : BitVec w) : Bool := (List.range w).all fun i => !m.getLsbD i || decide (k + i < n ∧ k + i < w)

theorem reads_bit {w n k : Nat} {m : BitVec w} (ok : reads w n k m = true) {i : Nat} (h : i < w) (on : m.getLsbD i = true) : k + i < n ∧ k + i < w := by
  have all := List.all_eq_true.mp ok i (List.mem_range.mpr h)
  rw [on] at all
  simpa using all

theorem lowRot {w n k : Nat} (y : BitVec 64) (m : BitVec w) (le : w ≤ 64) (small : k < w) (ok : reads w n k m = true) :
    BitVec.rotateRight (BitVec.setWidth w y) k &&& m = BitVec.rotateRight (BitVec.setWidth w (knownBits n y)) k &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  cases on : m.getLsbD i with
  | false => rw [Bool.and_false, Bool.and_false]
  | true =>
    obtain ⟨a, b⟩ := reads_bit ok hi on
    rw [Bool.and_true, Bool.and_true, BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt small]
    simp [show i < w - k by omega, BitVec.getLsbD_setWidth, a, b, show k + i < 64 by omega]

theorem lowRotX {n k : Nat} (y m : BitVec 64) (small : k < 64) (ok : reads 64 n k m = true) :
    BitVec.rotateRight y k &&& m = BitVec.rotateRight (knownBits n y) k &&& m := by
  have h := lowRot (w := 64) (n := n) y m (Nat.le_refl _) small ok
  rwa [BitVec.setWidth_eq, BitVec.setWidth_eq] at h

theorem lowAnd {w n : Nat} (y : BitVec 64) (m : BitVec w) (le : w ≤ 64) (ok : reads w n 0 m = true) :
    BitVec.setWidth w y &&& m = BitVec.setWidth w (knownBits n y) &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  cases on : m.getLsbD i with
  | false => rw [Bool.and_false, Bool.and_false]
  | true =>
    obtain ⟨a, b⟩ := reads_bit ok hi on
    simp [BitVec.getLsbD_setWidth, hi, show i < n by omega, show i < 64 by omega]

theorem lowAndX {n : Nat} (y m : BitVec 64) (ok : reads 64 n 0 m = true) : y &&& m = knownBits n y &&& m := by
  have h := lowAnd (w := 64) (n := n) y m (Nat.le_refl _) ok
  rwa [BitVec.setWidth_eq, BitVec.setWidth_eq] at h

/-! A bool in the forms in which gcc reads it without a branch. `h` comes from the callee's model. -/
theorem boolBitX {v : BitVec 8} (h : v = 0#8 ∨ v = 1#8) : BitVec.setWidth 64 v &&& 1#64 = 0#64 ↔ v = 0#8 := by
  rcases h with rfl | rfl <;> decide
theorem boolBitW {v : BitVec 8} (h : v = 0#8 ∨ v = 1#8) : BitVec.setWidth 32 v &&& 1#32 = 0#32 ↔ v = 0#8 := by
  rcases h with rfl | rfl <;> decide
theorem boolNot {v : BitVec 8} (h : v = 0#8 ∨ v = 1#8) : BitVec.setWidth 32 v ^^^ 1#32 = if v = 0#8 then 1#32 else 0#32 := by
  rcases h with rfl | rfl <;> decide
theorem byteW (v : BitVec 8) : BitVec.setWidth 32 v &&& 255#32 = BitVec.setWidth 32 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (255#32 : BitVec 32) = BitVec.setWidth 32 (BitVec.allOnes 8) by decide]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]
  by_cases b : i < 8
  · simp [b, hi]
  · simp [b, BitVec.getLsbD_of_ge v i (Nat.le_of_not_lt b)]
end CertiFFI.Card.Entry.CallSafety.Joint
end
