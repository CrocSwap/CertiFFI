/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeap
/-! `free(q); free(q); stop();` can't be proved: a block that was given back is not given out any more, and that it is, the claim asks at each call of `free`. An exit behind it changes nothing. -/
namespace CertiFFI.Card.Tests.JointClaim.TwoBlocks
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint IsaWitness.Std
set_option autoImplicit false

/-- `v`: the first call of `free`, with a pointer that is not NULL. `again`: a second one with the same pointer, whatever its state is. What the function owes there is false. -/
theorem twice {own : Own} {h : History} {k : Nat} {v t again : State} {r : Dealt} (goes : own.GoesOn h ⟨k, v, t, r⟩ (.system (.takes 0))) (some_ : arg 64 v 0 ≠ 0) (same : arg 64 again 0 = arg 64 v 0) :
    ¬ own.OwesBlock (⟨k, v, t, r⟩ :: h) again (.system (.takes 0)) := by
  rintro (zero | ⟨m, given, _⟩)
  · exact some_ (same.symm.trans zero)
  · exact (((goes.2 some_).2 _ _).mp given).2 same
end CertiFFI.Card.Tests.JointClaim.TwoBlocks
