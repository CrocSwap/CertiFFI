/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Heap
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.StoreEffect
/-!
# `CalleeSummary.Rep.FootprintStore`

Ported from lean-runtime cfc6ef4c `Representation/FootprintStore.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u
namespace Heap.FootprintRelated





/-- An executed store contained in an allocated cell preserves the complete
allocator/private/root-location footprint. Logical object contents are separate. -/
theorem store_cell (heap : Heap α) (before after : Mach) (old : heap.FootprintRelated before)
    (target : Cell α) (member : target ∈ heap.cells) (bytes : Nat) (address : BitVec 64)
    (bits : BitVec (bytes * 8)) (store : StoreEffect bytes address bits before after)
    (contains : (Heap.cellRegion target).Contains ⟨address, bytes⟩) :
    heap.FootprintRelated after := by
  refine { old with pages := ?_ }
  intro page pageMember
  have prior := old.pages page pageMember
  obtain ⟨metadata, metadataMember, _, same⟩ := old.pageMetadata page pageMember
  have metadataApart : page.metadata.Disjoint ⟨address, bytes⟩ := by
    have apart := old.cellsPrivate target member metadata metadataMember
    rw [same] at apart
    exact Region.disjoint_subregions page.metadata
        (Heap.cellRegion target) page.metadata _ apart.symm
      ⟨Nat.le_refl _, Nat.le_refl _⟩ contains
  have metaRead := store.extent_read page.metadata prior.metadataBounds metadataApart
  simp only [Page.metadata] at metaRead
  have freeRead : ∀ node, node ∈ page.active ++ page.localFree →
      readLE after.mem node 8 = readLE before.mem node 8 := by
    intro node free
    have blockMember : node ∈ page.blocks := prior.partition.mem_iff.mp
        (List.mem_append_left _ free)
    have apart := Region.disjoint_subregions _ _ _ _
        (old.freeCells page pageMember node free target member)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ contains
    have result := store.extent_read (page.block node) (prior.geometry node blockMember).2.2.2 apart
      0 8 (by decide) (by change 0 + 8 ≤ page.usableBytes; exact prior.usableHeader)
    simpa only [Page.block, BitVec.add_zero] using result
  refine { prior with
    activeHead := ?_, localHead := ?_, used := ?_, capacity := ?_, activeChain := ?_, localChain
        := ?_ }
  · rw [metaRead 8 8 (by decide) (by have := prior.metadataFits; omega)]; exact prior.activeHead
  · rw [metaRead 24 8 (by decide) (by have := prior.metadataFits; omega)]; exact prior.localHead
  · rw [metaRead 16 4 (by decide) (by have := prior.metadataFits; omega)]; exact prior.used
  · rw [metaRead 20 2 (by decide) (by have := prior.metadataFits; omega)]; exact prior.capacity
  · exact Alloc.FreeChain.transport _ _ _ prior.activeChain (fun node h => freeRead node
      (List.mem_append_left _ h))
  · exact Alloc.FreeChain.transport _ _ _ prior.localChain (fun node h => freeRead node
      (List.mem_append_right _ h))


end Heap.FootprintRelated
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
