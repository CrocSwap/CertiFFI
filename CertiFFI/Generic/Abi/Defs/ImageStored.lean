/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# Launch image content by construction (ImageAtLaunch witness, boss 00:41Z). Definitions only.

An ELF image's loadable segments as `(vaddr, filesz, memsz, data)`: the segment starts at `base +
vaddr` (`p_vaddr`, not the file offset), its first `filesz` bytes are `byteAt data j`, and the
rest up to `memsz` is zero (`execve`'s .bss fill). `imageStored byteAt base segs va` is that
content at `va` (`none` outside every segment), a function of the SAME segment data a launch
premise reads. So a launch record whose stored content is `imageStored` satisfies the premise by
construction, with no literal copy of the image and no per-byte proof. `SegsDisjoint` (pairwise
VA-disjoint) and `SegsFit` (every segment ends below `2 ^ 64`) are the two side conditions,
decided once per image.

`imageStored` is the IMAGE content only: bytes between or outside the segments are `none`
(unmapped by the image). Stack, heap and other launch memory are chosen separately, not here.
-/
@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Generic.Abi

/-- One loadable segment `(vaddr, filesz, memsz, data)`: `vaddr` is the base-relative `p_vaddr`
(NOT the file offset `p_offset`), and the file bytes are in any encoding `α`. -/
abbrev SegOf (α : Type) := Nat × Nat × Nat × α

/-- A segment with the file bytes as a lowercase hex string (the cited signer image form). -/
abbrev Seg := SegOf String

/-- Offset `o` (from the image base) lies in segment `s`. -/
def segHit {α : Type} (o : Nat) (s : SegOf α) : Bool :=
  decide (s.1 ≤ o) && decide (o < s.1 + s.2.2.1)

/-- The image content at `va`: the hit segment's file byte, zero in its tail, `none` outside. -/
def imageStored {α : Type} (byteAt : α → Nat → Option (BitVec 8)) (base : BitVec 64)
    (segs : List (SegOf α))
    (va : BitVec 64) : Option (BitVec 8) :=
  let o := (va - base).toNat
  match segs.find? (segHit o) with
  | some s => if o - s.1 < s.2.1 then byteAt s.2.2.2 (o - s.1) else some 0
  | none => none

/-- Two segments do not overlap. -/
def SegDisjoint {α : Type} (a b : SegOf α) : Prop := a.1 + a.2.2.1 ≤ b.1 ∨ b.1 + b.2.2.1 ≤ a.1

instance {α : Type} (a b : SegOf α) : Decidable (SegDisjoint a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The segments are pairwise disjoint. -/
def SegsDisjoint {α : Type} (segs : List (SegOf α)) : Prop := segs.Pairwise SegDisjoint

instance {α : Type} (segs : List (SegOf α)) : Decidable (SegsDisjoint segs) :=
  inferInstanceAs (Decidable (segs.Pairwise SegDisjoint))

/-- Every segment ends below `2 ^ 64`. -/
def SegsFit {α : Type} (segs : List (SegOf α)) : Prop := ∀ s ∈ segs, s.1 + s.2.2.1 < 2 ^ 64

instance {α : Type} (segs : List (SegOf α)) : Decidable (SegsFit segs) :=
  inferInstanceAs (Decidable (∀ s ∈ segs, _))

end CertiFFI.Generic.Abi
