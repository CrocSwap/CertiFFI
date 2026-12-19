/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.AllocationCells
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.AllocationFree

@[expose] public section
/-! Port of lean-runtime cfc6ef4c Representation/AllocationTransition for warm allocation. -/
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
namespace Heap

/-- Internal global transition from concrete allocation effects. The public
fetched producer discharges those effects. No allocator return, post-heap
relation or committed source payload is an entry assumption. -/
theorem allocation_preserves (heap : Heap α) (before after : Mach)
    (related : heap.Related before) (page : Page) (rest : List Page)
    (pages : heap.pages = page :: rest) (base : BitVec 64) (tail : List (BitVec 64))
    (active : page.active = base :: tail) (spec : ScalarCtor α)
    (usable : spec.request.usableBytes = page.usableBytes)
    (sizeClass : spec.request.sizeClass = page.sizeClass)
    (alignment : spec.request.layout.alignment ∣ page.alignment)
    (effects : AllocationEffects page.base base tail (page.allocated heap.cells).length
        spec.request before after)
    (vacant : ∀ root, root ∈ heap.roots → root.location ≠ .register ⟨0, by decide⟩)
    (registers : ∀ root, root ∈ heap.roots → ∀ index, root.location = .register index →
      after.gpr.get index = before.gpr.get index) :
    (heap.allocateAtHead page rest base tail spec).Related after := by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := related.pages page pageMember
  have fresh := heap.allocation_fresh before related page rest pages base tail
      active spec usable alignment
  have baseMember : base ∈ page.blocks := old.partition.mem_iff.mp (by simp [active])
  have restMember : ∀ p, p ∈ rest → p ∈ heap.pages := by
    intro p h; rw [pages]; exact List.mem_cons_of_mem _ h
  refine {
    cells := heap.allocation_cells before after related page rest pages base tail active spec
      usable alignment effects
    roots := heap.allocation_roots before after related page rest pages base tail active spec
      usable alignment effects registers
    pages := ?_
    objectIds := ?_
    objectBases := ?_
    rootIds := ?_
    rootLocations := ?_
    pageIds := ?_
    privateIds := related.privateIds
    objectFresh := ?_
    rootFresh := ?_
    pageFresh := ?_
    privateFresh := related.privateFresh
    rootAdmitted := ?_
    rootSlot := ?_
    rootSlotsApart := ?_
    cellPages := ?_
    unpagedPersistent := ?_
    pageMetadata := ?_
    privateBounds := related.privateBounds
    privateApart := related.privateApart
    cellsApart := ?_
    cellsPrivate := ?_
    blocksPrivate := ?_
    pagesApart := ?_
    freeCells := heap.allocation_free_cells before related page rest pages base tail
        active spec usable
    cellReadable := ?_
    cellWritable := ?_
    privateReadable := related.privateReadable
    privateWritable := related.privateWritable }
  · intro p member
    change p ∈ {page with active := tail} :: rest at member
    rcases List.mem_cons.mp member with rfl | member
    · exact heap.allocation_selected_page before after related page rest pages base tail active spec
        usable sizeClass alignment effects
    · exact heap.allocation_other_page before after related page rest pages base tail
        active spec effects p member
  · change (heap.nextObject :: heap.cells.map Cell.id).Nodup
    refine List.nodup_cons.mpr ⟨?_, related.objectIds⟩
    intro member
    obtain ⟨cell, member, same⟩ := List.mem_map.mp member
    exact (fresh.2.2.1 cell member).1 same
  · change (base :: heap.cells.map Cell.base).Nodup
    refine List.nodup_cons.mpr ⟨?_, related.objectBases⟩
    intro member
    obtain ⟨cell, member, same⟩ := List.mem_map.mp member
    exact (fresh.2.2.1 cell member).2 same
  · change (heap.nextRoot :: heap.roots.map Root.id).Nodup
    refine List.nodup_cons.mpr ⟨?_, related.rootIds⟩
    intro member
    obtain ⟨root, member, same⟩ := List.mem_map.mp member
    exact Nat.ne_of_lt (related.rootFresh root member) same
  · change (Location.register ⟨0, by decide⟩ :: heap.roots.map Root.location).Nodup
    refine List.nodup_cons.mpr ⟨?_, related.rootLocations⟩
    intro member
    obtain ⟨root, member, same⟩ := List.mem_map.mp member
    exact vacant root member same
  · have ids := related.pageIds
    rw [pages] at ids
    exact ids
  · intro cell member
    change cell ∈ heap.allocatedCell page base spec :: heap.cells at member
    change cell.id < heap.nextObject + 1
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (related.objectFresh cell member) (Nat.lt_succ_self _)
  · intro root member
    change root ∈ heap.storageRoot :: heap.roots at member
    change root.id < heap.nextRoot + 1
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (related.rootFresh root member) (Nat.lt_succ_self _)
  · intro p member
    change p ∈ {page with active := tail} :: rest at member
    rcases List.mem_cons.mp member with rfl | member
    · exact related.pageFresh page pageMember
    · exact related.pageFresh p (restMember p member)
  · intro root member
    change root ∈ heap.storageRoot :: heap.roots at member
    rcases List.mem_cons.mp member with rfl | member
    · trivial
    · exact related.rootAdmitted root member
  · intro root member address location
    change root ∈ heap.storageRoot :: heap.roots at member
    rcases List.mem_cons.mp member with rfl | member
    · cases location
    · exact related.rootSlot root member address location
  · intro first hf second hs different a b firstSlot secondSlot
    change first ∈ heap.storageRoot :: heap.roots at hf
    change second ∈ heap.storageRoot :: heap.roots at hs
    rcases List.mem_cons.mp hf with rfl | hf
    · cases firstSlot
    · rcases List.mem_cons.mp hs with rfl | hs
      · cases secondSlot
      · exact related.rootSlotsApart first hf second hs different a b firstSlot secondSlot
  · intro cell member id onPage
    change cell ∈ heap.allocatedCell page base spec :: heap.cells at member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨{page with active := tail}, List.mem_cons_self, Option.some.inj onPage⟩
    · obtain ⟨p, member, same⟩ := related.cellPages cell member id onPage
      rw [pages] at member
      rcases List.mem_cons.mp member with equal | member
      · subst p
        exact ⟨{page with active := tail}, List.mem_cons_self, same⟩
      · exact ⟨p, List.mem_cons_of_mem _ member, same⟩
  · intro cell member unpaged
    change cell ∈ heap.allocatedCell page base spec :: heap.cells at member
    rcases List.mem_cons.mp member with rfl | member
    · cases unpaged
    · exact related.unpagedPersistent cell member unpaged
  · intro p member
    change p ∈ {page with active := tail} :: rest at member
    rcases List.mem_cons.mp member with rfl | member
    · exact related.pageMetadata page pageMember
    · exact related.pageMetadata p (restMember p member)
  · intro first hf second hs different
    change first ∈ heap.allocatedCell page base spec :: heap.cells at hf
    change second ∈ heap.allocatedCell page base spec :: heap.cells at hs
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact False.elim (different rfl)
      · exact fresh.2.2.2.1 second hs
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.symm (fresh.2.2.2.1 first hf)
      · exact related.cellsApart first hf second hs different
  · intro cell member region regionMember
    change cell ∈ heap.allocatedCell page base spec :: heap.cells at member
    rcases List.mem_cons.mp member with rfl | member
    · exact fresh.2.2.2.2 region regionMember
    · exact related.cellsPrivate cell member region regionMember
  · intro p member node nodeMember region regionMember
    change p ∈ {page with active := tail} :: rest at member
    rcases List.mem_cons.mp member with rfl | member
    · exact related.blocksPrivate page pageMember node nodeMember region regionMember
    · exact related.blocksPrivate p (restMember p member) node nodeMember region regionMember
  · intro first hf second hs different a ha b hb
    change first ∈ {page with active := tail} :: rest at hf
    change second ∈ {page with active := tail} :: rest at hs
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact related.pagesApart page pageMember page pageMember different a ha b hb
      · exact related.pagesApart page pageMember second (restMember second hs) different a ha b hb
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact related.pagesApart first (restMember first hf) page pageMember different a ha b hb
      · exact related.pagesApart first (restMember first hf) second (restMember second hs)
          different a ha b hb
  · intro cell member offset bound
    change cell ∈ heap.allocatedCell page base spec :: heap.cells at member
    rcases List.mem_cons.mp member with rfl | member
    · exact old.blockReadable base baseMember offset
        (by simpa only [allocatedCell, ← usable] using bound)
    · exact related.cellReadable cell member offset bound
  · intro cell member offset bound
    change cell ∈ heap.allocatedCell page base spec :: heap.cells at member
    rcases List.mem_cons.mp member with rfl | member
    · exact old.blockWritable base baseMember offset
        (by simpa only [allocatedCell, ← usable] using bound)
    · exact related.cellWritable cell member offset bound

end Heap
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
