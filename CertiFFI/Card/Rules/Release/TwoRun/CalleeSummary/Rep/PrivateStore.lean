/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.FootprintStore
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayStoreFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Object
/-!
# `CalleeSummary.Rep.PrivateStore`: a store into the stack keeps the heap relation (D2309 C1)

The stack-region twin of `FootprintStore.store_cell` / `SArray.Heap.raw_store`: an executed
store contained in a stack private region, missing every root slot, with the root registers kept,
preserves `FootprintRelated` (page metadata is an allocator region, apart from the stack;
free blocks are apart from every private region) and the full `SArray.Heap.Related` (cells are
apart from private regions: `Cell.store_frame`). A callee's frame-record stores use it.
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true

namespace Heap.FootprintRelated

/-- **A store into a stack region keeps the footprint relation.** -/
theorem store_private (heap : Heap α) (before after : Mach) (old : heap.FootprintRelated before)
    (region : PrivateRegion) (member : region ∈ heap.privateRegions) (stack : region.kind = .stack)
    (bytes : Nat) (address : BitVec 64) (bits : BitVec (bytes * 8))
    (store : StoreEffect bytes address bits before after)
    (contains : region.region.Contains ⟨address, bytes⟩) :
    heap.FootprintRelated after := by
  refine { old with pages := ?_ }
  intro page pageMember
  have prior := old.pages page pageMember
  obtain ⟨metadata, metadataMember, kind, same⟩ := old.pageMetadata page pageMember
  have ids : metadata.id ≠ region.id := by
    intro h
    have e := eq_of_nodup_keys PrivateRegion.id heap.privateRegions old.privateIds metadata region
      metadataMember member h
    rw [e, stack] at kind
    cases kind
  have metadataApart : page.metadata.Disjoint ⟨address, bytes⟩ := by
    have apart := old.privateApart metadata metadataMember region member ids
    rw [same] at apart
    exact Region.disjoint_subregions page.metadata region.region page.metadata _ apart
      ⟨Nat.le_refl _, Nat.le_refl _⟩ contains
  have metaRead := store.extent_read page.metadata prior.metadataBounds metadataApart
  simp only [Page.metadata] at metaRead
  have freeRead : ∀ node, node ∈ page.active ++ page.localFree →
      readLE after.mem node 8 = readLE before.mem node 8 := by
    intro node free
    have blockMember : node ∈ page.blocks := prior.partition.mem_iff.mp
        (List.mem_append_left _ free)
    have apart := Region.disjoint_subregions _ _ _ _
        (old.blocksPrivate page pageMember node blockMember region member)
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

/-- A store missing every root slot, with the root registers kept, keeps every root word. -/
theorem store_root_words_apart (heap : Heap α) (before after : Mach)
    (old : heap.FootprintRelated before) (bytes : Nat) (address : BitVec 64)
    (bits : BitVec (bytes * 8)) (store : StoreEffect bytes address bits before after)
    (slots : ∀ root, root ∈ heap.roots → ∀ slot, root.location = .slot slot →
      (Region.mk slot 8).Disjoint ⟨address, bytes⟩)
    (registers : ∀ root, root ∈ heap.roots → ∀ reg, root.location = .register reg →
      after.gpr.get reg = before.gpr.get reg) :
    ∀ root, root ∈ heap.roots → root.location.read after = root.location.read before := by
  intro root hr
  cases location : root.location with
  | register reg => exact registers root hr reg location
  | slot slot =>
      change readLE after.mem slot 8 = readLE before.mem slot 8
      have admitted := old.rootAdmitted root hr
      rw [location] at admitted
      exact store.read_frame 8 slot admitted.1 (slots root hr slot location)

end Heap.FootprintRelated

namespace SArray

/-- **A store into a stack region keeps the full heap relation.** -/
theorem Heap.private_store (heap : Heap α) (before after : Mach) (old : heap.Related before)
    (region : PrivateRegion) (member : region ∈ heap.geometry.privateRegions)
    (stack : region.kind = .stack)
    (count : Nat) (address : BitVec 64) (bits : BitVec (count * 8))
    (store : StoreEffect count address bits before after)
    (contains : region.region.Contains ⟨address, count⟩)
    (slots : ∀ root, root ∈ heap.geometry.roots → ∀ slot, root.location = .slot slot →
      (Region.mk slot 8).Disjoint ⟨address, count⟩)
    (registers : ∀ root, root ∈ heap.geometry.roots → ∀ reg, root.location = .register reg →
      after.gpr.get reg = before.gpr.get reg) : heap.Related after := by
  have shadow : ∀ cell, cell ∈ heap.cells → cell.footprint ∈ heap.geometry.cells := by
    intro cell cm
    rw [old.footprintCells]
    exact List.mem_map.mpr ⟨cell, cm, rfl⟩
  have rootWords := old.footprint.store_root_words_apart heap.geometry before after count address
    bits store slots registers
  refine {
    footprintCells := old.footprintCells
    footprint := old.footprint.store_private heap.geometry before after region member stack count
      address bits store contains
    cells := ?_
    roots := ?_
    unpagedPersistent := old.unpagedPersistent}
  · intro cell cm
    have apart := old.footprint.cellsPrivate cell.footprint (shadow cell cm) region member
    apply cell.store_frame heap.geometry.roots before after (old.cells cell cm) count address bits
      store
    exact Region.disjoint_subregions _ _ _ _ apart ⟨Nat.le_refl _, Nat.le_refl _⟩ contains
  · intro root rm
    have prior := old.roots root rm
    unfold RootRelated at prior ⊢
    rw [rootWords root rm]
    exact prior

end SArray
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
