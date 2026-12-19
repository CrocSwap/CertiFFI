/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.AllocationFrame

@[expose] public section
/-! Port of lean-runtime cfc6ef4c Representation/AllocationPage for warm allocation. -/
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
namespace Heap

theorem allocation_selected_page (heap : Heap α) (before after : Mach)
    (related : heap.Related before) (page : Page) (rest : List Page)
    (pages : heap.pages = page :: rest) (base : BitVec 64) (tail : List (BitVec 64))
    (active : page.active = base :: tail) (spec : ScalarCtor α)
    (usable : spec.request.usableBytes = page.usableBytes)
    (sizeClass : spec.request.sizeClass = page.sizeClass)
    (alignment : spec.request.layout.alignment ∣ page.alignment)
    (effects : AllocationEffects page.base base tail (page.allocated heap.cells).length
        spec.request before after) :
    ({ page with active := tail } : Page).Related
      (heap.allocateAtHead page rest base tail spec).cells heap.permissions after := by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := related.pages page pageMember
  have baseMember : base ∈ page.blocks := old.partition.mem_iff.mp (by simp [active])
  have unique : (base :: (tail ++ page.localFree ++ page.allocatedBases heap.cells)).Nodup := by
    simpa only [active, List.cons_append] using old.partition.nodup_iff.mpr old.uniqueBlocks
  have remaining : ∀ node, node ∈ tail ++ page.localFree → node ∈ page.blocks ∧ node ≠ base := by
    intro node h
    constructor
    · exact old.partition.mem_iff.mp (by
        simp only [active, List.cons_append, List.mem_cons]
        exact Or.inr (List.mem_append_left _ h))
    · intro same
      subst node
      exact (List.nodup_cons.mp unique).1 (List.mem_append_left _ h)
  obtain ⟨metadata, metadataMember, _, metadataEq⟩ := related.pageMetadata page pageMember
  have metadataHeader : page.metadata.Disjoint ⟨base, 8⟩ := by
    have apart := related.blocksPrivate page pageMember base baseMember metadata metadataMember
    rw [metadataEq] at apart
    unfold Region.Disjoint Page.block at apart
    unfold Region.Disjoint
    simp only at apart ⊢
    have := old.usableHeader
    omega
  have metaFrame : ∀ offset size, 20 ≤ offset → 0 < size → offset + size ≤ page.metadataBytes →
      readLE after.mem (page.base + BitVec.ofNat 64 offset) size =
        readLE before.mem (page.base + BitVec.ofNat 64 offset) size := by
    intro offset size afterUsed positive fits
    have addr := CountStore.offset_toNat page.base page.metadataBytes offset
        old.metadataBounds (by omega)
    have p8 := CountStore.offset_toNat page.base page.metadataBytes 8 old.metadataBounds
      (by have := old.metadataFits; omega)
    apply effects.frame.read_frame
    · rw [addr]
      have bounds : page.base.toNat + page.metadataBytes ≤ 2^64 := old.metadataBounds
      omega
    · intro write member
      rcases List.mem_cons.mp member with rfl | member
      · exact Region.disjoint_subregions page.metadata ⟨base, 8⟩ _ _ metadataHeader
          (page.metadata.slice_contains old.metadataBounds offset size positive fits)
          ⟨Nat.le_refl _, Nat.le_refl _⟩
      · have same : write = ⟨page.base + 8#64, 12⟩ := by simpa using member
        subst write
        unfold Region.Disjoint
        simp only
        rw [addr, p8]
        right
        omega
  have freeFrame : ∀ node, node ∈ tail ++ page.localFree →
      readLE after.mem node 8 = readLE before.mem node 8 := by
    intro node member
    have h := remaining node member
    have apart := old.blocksApart node h.1 base baseMember h.2
    have headerApart : (page.block node).Disjoint ⟨base, 8⟩ := by
      unfold Region.Disjoint Page.block at apart ⊢
      simp only at apart ⊢
      have := old.usableHeader
      omega
    have metadataApart := related.blocksPrivate page pageMember node h.1 metadata metadataMember
    rw [metadataEq] at metadataApart
    have result := effects.extent_read (page.block node) (old.geometry node h.1).2.2.2
      page.metadataBytes old.metadataBounds (by have := old.metadataFits; omega)
      headerApart metadataApart 0 8 (by decide)
          (by change 0 + 8 ≤ page.usableBytes; exact old.usableHeader)
    simpa only [Page.block, BitVec.add_zero] using result
  have allocated : ({ page with active := tail } : Page).allocated
      (heap.allocateAtHead page rest base tail spec).cells =
      heap.allocatedCell page base spec :: page.allocated heap.cells := by
    simp [Page.allocated, allocateAtHead, allocatedCell]
  refine { old with
    partition := ?_
    activeHead := effects.head
    localHead := ?_
    used := ?_
    capacity := ?_
    activeChain := ?_
    localChain := ?_
    allocatedClass := ?_ }
  · simp only [Page.allocatedBases, allocated, List.map_cons]
    change List.Perm (tail ++ page.localFree ++ base :: page.allocatedBases heap.cells) page.blocks
    exact List.perm_middle.trans (by simpa only [active, List.cons_append] using old.partition)
  · rw [metaFrame 24 8 (by decide) (by decide) (by have := old.metadataFits; omega)]
    exact old.localHead
  · rw [allocated]
    simp only [List.length_cons]
    exact effects.used
  · rw [metaFrame 20 2 (by decide) (by decide) (by have := old.metadataFits; omega)]
    exact old.capacity
  · have chain := old.activeChain
    rw [active] at chain
    exact Alloc.FreeChain.transport _ _ tail chain.2
      (fun node h => freeFrame node (List.mem_append_left _ h))
  · exact Alloc.FreeChain.transport _ _ page.localFree old.localChain
      (fun node h => freeFrame node (List.mem_append_right _ h))
  · intro cell member onPage
    change cell ∈ heap.allocatedCell page base spec :: heap.cells at member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨usable, sizeClass, alignment⟩
    · exact old.allocatedClass cell member onPage

theorem allocation_other_page (heap : Heap α) (before after : Mach)
    (related : heap.Related before) (page : Page) (rest : List Page)
    (pages : heap.pages = page :: rest) (base : BitVec 64) (tail : List (BitVec 64))
    (active : page.active = base :: tail) (spec : ScalarCtor α)
    (effects : AllocationEffects page.base base tail (page.allocated heap.cells).length
        spec.request before after)
    (other : Page) (otherMember : other ∈ rest) :
    other.Related (heap.allocateAtHead page rest base tail spec).cells heap.permissions after := by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have otherIn : other ∈ heap.pages := by rw [pages]; exact List.mem_cons_of_mem _ otherMember
  have selected := related.pages page pageMember
  have old := related.pages other otherIn
  have different : other.id ≠ page.id := by
    have ids := related.pageIds
    rw [pages] at ids
    intro same
    exact (List.nodup_cons.mp ids).1 (List.mem_map.mpr ⟨other, otherMember, same⟩)
  have baseMember : base ∈ page.blocks := selected.partition.mem_iff.mp (by simp [active])
  have metaHeader : other.metadata.Disjoint ⟨base, 8⟩ := by
    obtain ⟨region, member, _, same⟩ := related.pageMetadata other otherIn
    have apart := related.blocksPrivate page pageMember base baseMember region member
    rw [same] at apart
    unfold Region.Disjoint Page.block at apart
    unfold Region.Disjoint
    simp only at apart ⊢
    have := selected.usableHeader
    omega
  have metaApart := heap.page_metadata_apart before related other otherIn page pageMember different
  have metaRead := effects.extent_read other.metadata old.metadataBounds page.metadataBytes
    selected.metadataBounds (by have := selected.metadataFits; omega) metaHeader metaApart
  simp only [Page.metadata] at metaRead
  have freeRead : ∀ node, node ∈ other.active ++ other.localFree →
      readLE after.mem node 8 = readLE before.mem node 8 := by
    intro node member
    have blockMember : node ∈ other.blocks := old.partition.mem_iff.mp
        (List.mem_append_left _ member)
    have headerApart : (other.block node).Disjoint ⟨base, 8⟩ := by
      have apart := related.pagesApart other otherIn page pageMember
          different node blockMember base baseMember
      unfold Region.Disjoint Page.block at apart ⊢
      simp only at apart ⊢
      have := selected.usableHeader
      omega
    obtain ⟨region, regionMember, _, same⟩ := related.pageMetadata page pageMember
    have metaApart := related.blocksPrivate other otherIn node blockMember region regionMember
    rw [same] at metaApart
    have frame := effects.extent_read (other.block node) (old.geometry node blockMember).2.2.2
      page.metadataBytes selected.metadataBounds (by have := selected.metadataFits; omega)
      headerApart metaApart 0 8 (by decide)
          (by change 0 + 8 ≤ other.usableBytes; exact old.usableHeader)
    simpa only [Page.block, BitVec.add_zero] using frame
  have allocated : other.allocated (heap.allocateAtHead page rest base tail spec).cells =
      other.allocated heap.cells := by
    simp [Page.allocated, allocateAtHead, allocatedCell, Ne.symm different]
  refine { old with
    partition := ?_
    activeHead := ?_
    localHead := ?_
    used := ?_
    capacity := ?_
    activeChain := ?_
    localChain := ?_
    allocatedClass := ?_ }
  · simpa only [Page.allocatedBases, allocated] using old.partition
  · rw [metaRead 8 8 (by decide)
      (by change 8 + 8 ≤ other.metadataBytes; have := old.metadataFits; omega)]
    exact old.activeHead
  · rw [metaRead 24 8 (by decide)
      (by change 24 + 8 ≤ other.metadataBytes; have := old.metadataFits; omega)]
    exact old.localHead
  · rw [allocated, metaRead 16 4 (by decide)
      (by change 16 + 4 ≤ other.metadataBytes; have := old.metadataFits; omega)]
    exact old.used
  · rw [metaRead 20 2 (by decide)
      (by change 20 + 2 ≤ other.metadataBytes; have := old.metadataFits; omega)]
    exact old.capacity
  · exact Alloc.FreeChain.transport _ _ other.active old.activeChain
      (fun node h => freeRead node (List.mem_append_left _ h))
  · exact Alloc.FreeChain.transport _ _ other.localFree old.localChain
      (fun node h => freeRead node (List.mem_append_right _ h))
  · intro cell member onPage
    change cell ∈ heap.allocatedCell page base spec :: heap.cells at member
    rcases List.mem_cons.mp member with rfl | member
    · have impossible : page.id = other.id := Option.some.inj onPage
      exact False.elim (different impossible.symm)
    · exact old.allocatedClass cell member onPage

end Heap
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
