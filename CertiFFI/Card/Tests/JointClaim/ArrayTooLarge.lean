/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap

/-! Trials for the size in the contract of `reallocarray`: a product that doesn't fit into 64 bits. The product is a natural number. So an answer with a block of as many bytes as the product has modulo 2^64 isn't allowed, and NULL is the only one left. -/
namespace CertiFFI.Card.Tests.JointClaim.ArrayTooLarge
open CertiFFI.Card.Entry IsaWitness.Release.Export.Entry.CallSafety CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- 2^60 + 1 elements of 16 bytes. -/
def count : BitVec 64 := BitVec.ofNat 64 (2^60 + 1)
def size : BitVec 64 := 16#64

/-- A machine that multiplies with 64 bits gets 16: a block of 16 bytes would be far too small. -/
theorem wraps : (count * size).toNat = 16 := by decide +kernel
theorem product : count.toNat * size.toNat = 2^64 + 16 := by decide +kernel

/-- The size that the contract asks for is the product itself, not what is left of it in 64 bits. -/
theorem asked {v : State} (one : arg 64 v 1 = count) (two : arg 64 v 2 = size) : (Size.times 1 2).of v = 2^64 + 16 := by
  show (arg 64 v 1).toNat * (arg 64 v 2).toNat = _
  rw [one, two]; exact product

/-- So only NULL is left. -/
theorem only_null {own : Own} {h : History} {c : Call} (one : arg 64 c.first 1 = count) (two : arg 64 c.first 2 = size)
    (go : own.GoesOn h c (.system (Known.blocks .reallocarray))) : arg 64 c.back 0 = 0#64 :=
  reallocarray_too_large go (by rw [one, two, product]; decide)

/-- And then the old block is still given out: nothing that was given out before is gone. -/
theorem old_block_stays {own : Own} {h : History} {c : Call} (one : arg 64 c.first 1 = count) (two : arg 64 c.first 2 = size)
    (go : own.GoesOn h c (.system (Known.blocks .reallocarray))) : own.Same h (c :: h) := by
  rcases go with ⟨_, same, _⟩ | ⟨⟨m, fresh⟩, _⟩
  · exact same
  · have room := fresh.size
    rw [asked one two] at room
    omega

end CertiFFI.Card.Tests.JointClaim.ArrayTooLarge
