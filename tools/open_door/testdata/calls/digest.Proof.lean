module
public import OpenDoor.digest.Memory
@[expose] public noncomputable section
namespace OpenDoor.digest
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The low 32 bits of `used`, of `limit`, of their sum and of their xor. -/
def model (m : Mem) : After :=
  { o := [(m.c.used).setWidth 32, (m.c.limit).setWidth 32, (m.c.used + m.c.limit).setWidth 32, (m.c.used ^^^ m.c.limit).setWidth 32] }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c => way0 c (by
    dsimp only [model]
    congr 1; congr 1; congr 1; congr 1
    · rw [BitVec.add_comm]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.add_mod]
    · congr 1
      rw [BitVec.xor_comm]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi])
end OpenDoor.digest
end
