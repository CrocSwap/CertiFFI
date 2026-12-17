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

Segment data are 4096-byte chunks of little-endian 32-byte `Nat` pieces (`chunkByteAt`), not hex
strings. The kernel reads a byte with two list walks and a GMP shift, so `ProgramFacts.Ok` is
decided per program in seconds. (A 4 KB hex string exhausts 12 GB under `decide +kernel`.)
The generator `tools/card-gen/programfacts.py` emits each instance from the sha-pinned ELF.
-/
@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Generic.Abi

/-- Byte `j` of data stored as 4096-byte chunks, each a list of 128 little-endian 32-byte pieces
(`none` past the end). Two short list walks and a GMP shift: kernel-cheap. Every literal fits on
one line. -/
def chunkByteAt (cs : List (List Nat)) (j : Nat) : Option (BitVec 8) :=
  ((cs[j / 4096]?).bind fun c => c[(j % 4096) / 32]?).map fun n =>
    BitVec.ofNat 8 (n >>> (8 * (j % 32)))

/-- A program's base-free facts. `loads` holds the PT_LOADs `(vaddr, filesz, memsz, chunks)` with
their `p_flags`, in ONE list. `card` is the card's code, base-relative (`Image.entry` is an
offset). `sealOff` is the seal marker (D-SEALMARK): the saved-LR offset whose presence in the
frame chain means the seal has returned. -/
structure ProgramFacts where
  loads : List (SegOf (List (List Nat)) × Nat)
  entryOff : Nat
  card : Image
  sealOff : Nat
  span : Nat

namespace ProgramFacts

/-- The segments without their flags. -/
def segs (p : ProgramFacts) : List (SegOf (List (List Nat))) := p.loads.map Prod.fst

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

instance (p : ProgramFacts) : Decidable p.Ok := by unfold Ok; infer_instance

end ProgramFacts
end CertiFFI.Generic.Abi
