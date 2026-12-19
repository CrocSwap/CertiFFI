/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.CountFrame

public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.AllocationEffects
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Allocation
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Separation

@[expose] public section
/-! Port of lean-runtime cfc6ef4c Representation/AllocationFrame for warm allocation. -/
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
namespace AllocationEffects

theorem extent_byte {page base : BitVec 64} {tail : List (BitVec 64)}
    {used : Nat} {request : AllocRequest} {before after : Mach}
    (effects : AllocationEffects page base tail used request before after)
    (region : Region) (metadataBytes : Nat) (metadataBounds : page.toNat + metadataBytes ≤ 2^64)
    (metadataFits : 20 ≤ metadataBytes)
    (headerApart : region.Disjoint ⟨base, 8⟩)
        (metadataApart : region.Disjoint ⟨page, metadataBytes⟩)
    (address : BitVec 64) (inside : InRegion region.base region.bytes address) :
    after.mem address = before.mem address := by
  apply effects.frame address
  intro write member
  rcases List.mem_cons.mp member with rfl | member
  · exact region.byte_not_inside _ headerApart address inside
  · have equal : write = ⟨page + 8#64, 12⟩ := by simpa using member
    subst write
    have contains := Region.slice_contains ⟨page, metadataBytes⟩ metadataBounds 8 12
      (by decide) metadataFits
    exact region.byte_not_inside _
      (Region.disjoint_subregions region ⟨page, metadataBytes⟩ region _ metadataApart
        ⟨Nat.le_refl _, Nat.le_refl _⟩ contains) address inside

theorem extent_read {page base : BitVec 64} {tail : List (BitVec 64)}
    {used : Nat} {request : AllocRequest} {before after : Mach}
    (effects : AllocationEffects page base tail used request before after)
    (region : Region) (bounds : region.WellFormed)
    (metadataBytes : Nat) (metadataBounds : page.toNat + metadataBytes ≤ 2^64)
    (metadataFits : 20 ≤ metadataBytes)
    (headerApart : region.Disjoint ⟨base, 8⟩)
        (metadataApart : region.Disjoint ⟨page, metadataBytes⟩)
    (offset size : Nat) (positive : 0 < size) (fits : offset + size ≤ region.bytes) :
    readLE after.mem (region.base + BitVec.ofNat 64 offset) size =
      readLE before.mem (region.base + BitVec.ofNat 64 offset) size := by
  have slice := region.slice_contains bounds offset size positive fits
  have addr := CountStore.offset_toNat region.base region.bytes offset bounds (by omega)
  apply effects.frame.read_frame
  · rw [addr]; exact Nat.le_trans (by omega) bounds
  · intro write member
    apply Region.disjoint_subregions region write _ write _ slice ⟨Nat.le_refl _, Nat.le_refl _⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact headerApart
    · have equal : write = ⟨page + 8#64, 12⟩ := by simpa using member
      subst write
      exact Region.disjoint_subregions region ⟨page, metadataBytes⟩ region _ metadataApart
        ⟨Nat.le_refl _, Nat.le_refl _⟩
        (Region.slice_contains ⟨page, metadataBytes⟩ metadataBounds 8 12 (by decide) metadataFits)

end AllocationEffects
namespace Heap

theorem allocation_cell_apart (heap : Heap α) (state : Mach) (related : heap.Related state)
    (page : Page) (pageMember : page ∈ heap.pages) (base : BitVec 64) (free : base ∈ page.active)
    (cell : Cell α) (member : cell ∈ heap.cells) :
    (cellRegion cell).Disjoint ⟨base, 8⟩ ∧ (cellRegion cell).Disjoint page.metadata := by
  have old := related.pages page pageMember
  have apart := related.freeCells page pageMember base (List.mem_append_left _ free) cell member
  have headerApart : (cellRegion cell).Disjoint ⟨base, 8⟩ := by
    unfold Region.Disjoint Page.block at apart
    unfold Region.Disjoint
    simp only at apart ⊢
    have := old.usableHeader
    omega
  obtain ⟨metadata, metadataMember, _, same⟩ := related.pageMetadata page pageMember
  exact ⟨headerApart, same ▸ related.cellsPrivate cell member metadata metadataMember⟩

theorem allocation_cell_bytes (heap : Heap α) (before after : Mach) (related : heap.Related before)
    (page : Page) (pageMember : page ∈ heap.pages) (base : BitVec 64) (free : base ∈ page.active)
    (tail : List (BitVec 64)) (used : Nat) (request : AllocRequest)
    (effects : AllocationEffects page.base base tail used request before after)
    (cell : Cell α) (member : cell ∈ heap.cells) :
    (Header.read cell.base after) = Header.read cell.base before ∧
      cell.payloadBytes after = cell.payloadBytes before := by
  have old := related.pages page pageMember
  have bounds := (related.cells cell member).wellFormed.2.2
  have apart := heap.allocation_cell_apart before related page pageMember base free cell member
  have slice := effects.extent_read (cellRegion cell) bounds page.metadataBytes old.metadataBounds
    (by have := old.metadataFits; omega) apart.1 apart.2
  have fits := cell.spec.request.fits
  have header := cell.spec.request.layout.headerFits
  have rc := slice 0 4 (by decide) (by change 0 + 4 ≤ cell.spec.request.usableBytes; omega)
  have size := slice 4 2 (by decide) (by change 4 + 2 ≤ cell.spec.request.usableBytes; omega)
  have other := slice 6 1 (by decide) (by change 6 + 1 ≤ cell.spec.request.usableBytes; omega)
  have tag := slice 7 1 (by decide) (by change 7 + 1 ≤ cell.spec.request.usableBytes; omega)
  constructor
  · simp only [cellRegion, BitVec.add_zero] at rc size other tag
    simp only [Header.read, rc, size, other, tag]
  · funext offset
    apply effects.extent_byte (cellRegion cell) page.metadataBytes old.metadataBounds
      (by have := old.metadataFits; omega) apart.1 apart.2
    have addr := CountStore.offset_toNat cell.base cell.spec.request.usableBytes (8 + offset.val)
      bounds (by have := offset.isLt; omega)
    unfold InRegion cellRegion
    simp only
    rw [addr]
    have := offset.isLt
    omega

end Heap
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
