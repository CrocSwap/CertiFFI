/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SecondPiece.Example
/-! Wrong versions of second_piece.c: the byte that the function writes lies in a buffer, in a struct, or a header asks for that to be allowed.
WHY IT MATTERS: the function stores its 0 first. With `out` on the first byte of the buffer it reads that 0 afterwards and leaves 0 there, where the model says 7. -/
noncomputable section
namespace CertiFFI.Card.Tests.SecondPiece.Wrong
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open Example
set_option autoImplicit false
/-- The areas of the example call, but for `out`, which stands at `a` here. -/
abbrev areasWith (a : BitVec 64) : List Area := [⟨true, 0x2000#64, 0⟩, ⟨true, a, 1⟩, ⟨false, 0x100000000#64, 32⟩, ⟨false, 0x100000000#64, 0⟩, ⟨false, 0x100000020#64, 2⟩]
theorem right_ : ApartAll header.meet (areasWith (BitVec.ofNat 64 outAt)) := out_apart
/-- `out` on the first byte of the buffer: the premise on the areas is false. -/
theorem on_buffer : ¬ ApartAll header.meet (areasWith 0x100000020#64) := by
  intro h
  rcases h 1 4 (by decide) (by decide) (by decide) with ⟨no, _⟩ | no | ⟨no, _⟩ | no
  · cases no
  · exact absurd (no 0 (by decide)) (by decide)
  · cases no
  · cases no
/-- On its last byte. -/
theorem on_last : ¬ ApartAll header.meet (areasWith 0x100000021#64) := by
  intro h
  rcases h 1 4 (by decide) (by decide) (by decide) with ⟨no, _⟩ | no | ⟨no, _⟩ | no
  · cases no
  · exact absurd (no 1 (by decide)) (by decide)
  · cases no
  · cases no
/-- On the field `len` of the second piece. -/
theorem on_struct : ¬ ApartAll header.meet (areasWith 0x100000018#64) := by
  intro h
  rcases h 1 2 (by decide) (by decide) (by decide) with ⟨no, _⟩ | no | ⟨no, _⟩ | no
  · cases no
  · exact absurd (no 24 (by decide)) (by decide)
  · cases no
  · cases no
/-- Right behind the buffer is allowed. -/
theorem behind_buffer : ApartAll header.meet (areasWith 0x100000022#64) := apart_or_read (by decide)
/-- A header can't declare that `out` may meet a buffer or the structs. -/
theorem no_meet_buffer : ({ header with meet := [(1, 4, .any)] } : Header).sound 0 = false := by decide +kernel
theorem no_meet_struct : ({ header with meet := [(1, 2, .any)] } : Header).sound 0 = false := by decide +kernel
#print axioms on_buffer
#print axioms no_meet_buffer
end CertiFFI.Card.Tests.SecondPiece.Wrong
end
