/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Abi.Defs.Abi
public import CertiFFI.Generic.Abi.Defs.ImageStored
/-!
# Program facts for the deployment contract (Doug D2087/D2103, pipeline §9). Definitions only.

The per-program, chip-independent, BASE-FREE side of `C(D) ∧ ProgramFacts p → TrustV p D`:
the image's loadable segments with their `p_flags`, the ELF entry, the card's code as an `Image`,
the seal return offset and the image's VA extent. There is no footprint field: the footprint is
C-side (`AdmissibleFootprint r`). There is no base: the launch record supplies it.

Segment data are little-endian 4096-byte chunks as `Nat`s (`chunkByteAt`), not hex strings. The
kernel reads a byte with GMP shift arithmetic, so `ProgramFacts.Ok` is decided per program in
seconds. (A 4 KB hex string exhausts 12 GB under `decide +kernel`.) The generator
`tools/card-gen/programfacts.py` emits each instance from the sha-pinned ELF.
-/
@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Generic.Abi

/-- Byte `j` of data stored as little-endian 4096-byte chunks (`none` past the last chunk). -/
def chunkByteAt (cs : List Nat) (j : Nat) : Option (BitVec 8) :=
  (cs[j / 4096]?).map fun n => BitVec.ofNat 8 (n >>> (8 * (j % 4096)))

/-- A program's base-free facts. `loads` holds the PT_LOADs `(off, filesz, memsz, chunks)` with
their `p_flags`, in ONE list. `card` is the card's code, base-relative (`Image.entry` is an
offset). -/
structure ProgramFacts where
  loads : List (SegOf (List Nat) × Nat)
  entryOff : Nat
  card : Image
  sealOff : Nat
  span : Nat

namespace ProgramFacts

/-- The segments without their flags. -/
def segs (p : ProgramFacts) : List (SegOf (List Nat)) := p.loads.map Prod.fst

/-- The image content at load base `base` (`imageStored`, by construction). -/
def stored (p : ProgramFacts) (base : VA) : VA → Option (BitVec 8) :=
  imageStored chunkByteAt base p.segs

/-- `PF_X`. -/
def pfX : Nat := 1

/-- The facts are consistent: the segments are disjoint, fit, and lie inside `span`. Every card
byte is in the file part of an executable segment and equals the image byte there. The seal and
the entry lie inside the image. -/
def Ok (p : ProgramFacts) : Prop :=
  -- disjoint / fit / inside `span`
  SegsDisjoint p.segs ∧ SegsFit p.segs ∧ (∀ s ∈ p.segs, s.1 + s.2.2.1 ≤ p.span) ∧
  -- exec: every card byte in the file part of a PF_X segment
  (∀ k, k < p.card.len → ∃ s ∈ p.loads, s.2 &&& pfX = pfX ∧
    s.1.1 ≤ p.card.entry + k ∧ p.card.entry + k < s.1.1 + s.1.2.1) ∧
  -- code: the card's bytes are the image's (base 0)
  p.card.code.length = p.card.len ∧
  (∀ k (h : k < p.card.code.length),
    p.stored 0 (BitVec.ofNat 64 (p.card.entry + k)) = some p.card.code[k]) ∧
  -- seal and entry inside the image
  p.sealOff < p.span ∧ p.entryOff < p.span

end ProgramFacts
end CertiFFI.Generic.Abi
