module
public import OpenDoor.split.Memory
@[expose] public noncomputable section
namespace OpenDoor.split
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The upper half of `x`, then the lower half. What was there before plays no part. -/
def model (m : Mem) (x : BitVec 64) : Mem :=
  { m with a := [x >>> 32, ((x.setWidth 32).setWidth 64)] }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c x => way0 c (by
    dsimp only [model]
    congr 1; congr 1; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    by_cases h : i < 32
    · have : (4294967295 : Nat).testBit i = true := by
        have : 4294967295 = 2^32 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h
      simp [hi, h, this]
    · have : (4294967295 : Nat).testBit i = false := by
        have : 4294967295 = 2^32 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h
      simp [hi, h, this])
end OpenDoor.split
end
