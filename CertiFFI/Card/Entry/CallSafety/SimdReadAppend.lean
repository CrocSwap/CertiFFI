/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep

/-! Join adjacent little-endian reads of equal size in the same snapshot.
The low half is at the lower address. No data alignment is required. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdAccess
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep IsaWitness.Std
set_option autoImplicit false

theorem readAppend {s : State} {V : Bytes} {p : BitVec 64} {n : Nat}
    {lo hi : BitVec (n * 8)}
    (lower : ReadOK s V p n lo)
    (upper : ReadOK s V (p + BitVec.ofNat 64 n) n hi) :
    ReadOK s V p (n+n) ((hi ++ lo).cast (Nat.add_mul n n 8).symm) := by
  constructor
  · intro i lt
    rw [BitVec.extractLsb'_cast]
    by_cases low : i < n
    · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      exact lower.bytes i low
    · obtain ⟨j,hj,rfl⟩ : ∃ j < n, i = n+j := ⟨i-n,by omega,by omega⟩
      rw [BitVec.extractLsb'_append_eq_of_le (by omega),
        show 8 * (n+j) - n * 8 = 8 * j by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact upper.bytes j hj
  · intro i lt
    by_cases low : i < n
    · exact lower.normal i low
    · obtain ⟨j,hj,rfl⟩ : ∃ j < n, i = n+j := ⟨i-n,by omega,by omega⟩
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact upper.normal j hj
  · have low := lower.low
    have high := upper.low
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show p.toNat + n < 2^64 by omega)] at high
    omega

end CertiFFI.Card.Entry.CallSafety.SimdAccess
end
