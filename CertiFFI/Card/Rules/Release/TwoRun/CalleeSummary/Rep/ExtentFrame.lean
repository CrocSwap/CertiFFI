/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.MemoryFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Separation
/-!
# `CalleeSummary.Rep.ExtentFrame`

Ported from lean-runtime cfc6ef4c `Representation/ExtentFrame.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u



namespace MemoryFrame

theorem extent_read {writes : List Region} {before after : Mach}
    (frame : MemoryFrame writes before after)
    (region : Region) (bounds : region.WellFormed)
    (apart : ∀ write, write ∈ writes → region.Disjoint write)
    (offset size : Nat) (positive : 0 < size) (fits : offset + size ≤ region.bytes) :
    readLE after.mem (region.base + BitVec.ofNat 64 offset) size =
      readLE before.mem (region.base + BitVec.ofNat 64 offset) size := by
  have contains := region.slice_contains bounds offset size positive fits
  have address := CountStore.offset_toNat region.base region.bytes offset bounds (by omega)
  apply read_frame writes before after frame
  · rw [address]; exact Nat.le_trans (by omega) bounds
  · intro write member
    exact Region.disjoint_subregions region write _ write (apart write member) contains
      ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem extent_byte {writes : List Region} {before after : Mach}
    (frame : MemoryFrame writes before after)
    (region : Region) (apart : ∀ write, write ∈ writes → region.Disjoint write)
    (address : BitVec 64) (inside : InRegion region.base region.bytes address) :
    after.mem address = before.mem address := by
  apply frame address
  intro write member
  exact region.byte_not_inside write (apart write member) address inside

theorem cell_bytes {writes : List Region} {before after : Mach}
    (frame : MemoryFrame writes before after)
    (cell : Cell α) (bounds : cell.object.WellFormed)
    (apart : ∀ write, write ∈ writes → (Heap.cellRegion cell).Disjoint write) :
    Header.read cell.base after = Header.read cell.base before ∧
      cell.payloadBytes after = cell.payloadBytes before := by
  have fits := cell.spec.request.fits
  have header := cell.spec.request.layout.headerFits
  have slice := frame.extent_read (Heap.cellRegion cell) bounds.2.2 apart
  have rc := slice 0 4 (by decide) (by change 0 + 4 ≤ cell.spec.request.usableBytes; omega)
  have size := slice 4 2 (by decide) (by change 4 + 2 ≤ cell.spec.request.usableBytes; omega)
  have other := slice 6 1 (by decide) (by change 6 + 1 ≤ cell.spec.request.usableBytes; omega)
  have tag := slice 7 1 (by decide) (by change 7 + 1 ≤ cell.spec.request.usableBytes; omega)
  constructor
  · simp only [Heap.cellRegion, BitVec.add_zero] at rc size other tag
    simp only [Header.read, rc, size, other, tag]
  · funext offset
    apply frame.extent_byte (Heap.cellRegion cell) apart
    have address := CountStore.offset_toNat cell.base cell.spec.request.usableBytes (8 + offset.val)
      bounds.2.2 (by have := offset.isLt; omega)
    unfold InRegion Heap.cellRegion
    simp only
    rw [address]
    have := offset.isLt
    omega

end MemoryFrame

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
