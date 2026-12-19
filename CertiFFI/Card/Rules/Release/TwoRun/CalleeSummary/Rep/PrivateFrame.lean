/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.PrivateFrameDefs

public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.ExtentFrame

public section
/-! Port of lean-runtime cfc6ef4c Representation/PrivateFrame for warm allocation. -/
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
namespace Heap

/-- Global unchanged-heap transport through actual private writes/register
steps. The caller derives the byte and register effects from fetched execution;
no post-heap invariant is assumed. Existing root slots must survive the writes. -/
theorem private_frame_preserves (heap : Heap α) (before after : Mach) (related : heap.Related
    before)
    (writes : List Region) (frame : MemoryFrame writes before after) (privateWrites :
        heap.PrivateWrites writes)
    (registers : ∀ root, root ∈ heap.roots → ∀ index, root.location = .register index →
      after.gpr.get index = before.gpr.get index)
    (slots : ∀ root, root ∈ heap.roots → ∀ address, root.location = .slot address →
      ∀ write, write ∈ writes → (Region.mk address 8).Disjoint write) : heap.Related after := by
  have cellApart : ∀ cell, cell ∈ heap.cells → ∀ write, write ∈ writes → (cellRegion
      cell).Disjoint write := by
    intro cell member write writeMember
    obtain ⟨region, regionMember, contains, _⟩ := privateWrites write writeMember
    exact Region.disjoint_subregions (cellRegion cell) region.region (cellRegion cell) write
      (related.cellsPrivate cell member region regionMember) ⟨Nat.le_refl _, Nat.le_refl _⟩ contains
  have rootRead : ∀ root, root ∈ heap.roots → root.location.read after = root.location.read
      before := by
    intro root member
    cases location : root.location with
    | register index => exact registers root member index location
    | slot address =>
        have admitted := related.rootAdmitted root member
        rw [location] at admitted
        exact MemoryFrame.read_frame writes before after frame address 8 admitted.1
          (slots root member address location)
  refine { related with cells := ?_, roots := ?_, pages := ?_ }
  · intro cell member
    have old := related.cells cell member
    have bytes := frame.cell_bytes cell old.wellFormed (cellApart cell member)
    refine ⟨old.wellFormed, old.nonScalar, ?_, ?_, ?_,
      by simpa only [Cell.PayloadRelated, bytes.2] using old.payload, ?_⟩
    · rw [bytes.1]; exact old.size
    · rw [bytes.1]; exact old.other
    · rw [bytes.1]; exact old.tag
    · unfold Cell.CountsRelated
      rw [bytes.1]
      exact old.counts
  · intro root member
    have old := related.roots root member
    unfold RootRelated at old ⊢
    rw [rootRead root member]
    exact old
  · intro page member
    have old := related.pages page member
    have metadataApart : ∀ write, write ∈ writes → page.metadata.Disjoint write := by
      intro write writeMember
      obtain ⟨region, regionMember, contains, notPage⟩ := privateWrites write writeMember
      have apart := heap.private_metadata_apart before related page member region regionMember
          (notPage page member)
      exact Region.disjoint_subregions page.metadata region.region page.metadata write
          (Or.symm apart)
        ⟨Nat.le_refl _, Nat.le_refl _⟩ contains
    have metaRead := frame.extent_read page.metadata old.metadataBounds metadataApart
    simp only [Page.metadata] at metaRead
    have freeRead : ∀ node, node ∈ page.active ++ page.localFree →
        readLE after.mem node 8 = readLE before.mem node 8 := by
      intro node free
      have blockMember : node ∈ page.blocks := old.partition.mem_iff.mp
          (List.mem_append_left _ free)
      have apart : ∀ write, write ∈ writes → (page.block node).Disjoint write := by
        intro write writeMember
        obtain ⟨region, regionMember, contains, _⟩ := privateWrites write writeMember
        exact Region.disjoint_subregions (page.block node) region.region (page.block node) write
          (related.blocksPrivate page member node blockMember region regionMember)
          ⟨Nat.le_refl _, Nat.le_refl _⟩ contains
      have result := frame.extent_read (page.block node) (old.geometry node blockMember).2.2.2 apart
        0 8 (by decide) (by change 0 + 8 ≤ page.usableBytes; exact old.usableHeader)
      simpa only [Page.block, BitVec.add_zero] using result
    refine { old with
      activeHead := ?_, localHead := ?_, used := ?_, capacity := ?_, activeChain := ?_,
          localChain := ?_ }
    · rw [metaRead 8 8 (by decide) (by have := old.metadataFits; omega)]; exact old.activeHead
    · rw [metaRead 24 8 (by decide) (by have := old.metadataFits; omega)]; exact old.localHead
    · rw [metaRead 16 4 (by decide) (by have := old.metadataFits; omega)]; exact old.used
    · rw [metaRead 20 2 (by decide) (by have := old.metadataFits; omega)]; exact old.capacity
    · exact Alloc.FreeChain.transport _ _ _ old.activeChain (fun node h => freeRead node
        (List.mem_append_left _ h))
    · exact Alloc.FreeChain.transport _ _ _ old.localChain (fun node h => freeRead node
        (List.mem_append_right _ h))

end Heap
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
