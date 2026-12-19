/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.AllocationPage

@[expose] public section
/-! Port of lean-runtime cfc6ef4c Representation/AllocationFree for warm allocation. -/
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
namespace Heap

theorem allocation_free_cells (heap : Heap α) (before : Mach)
    (related : heap.Related before) (page : Page) (rest : List Page)
    (pages : heap.pages = page :: rest) (base : BitVec 64) (tail : List (BitVec 64))
    (active : page.active = base :: tail) (spec : ScalarCtor α)
    (usable : spec.request.usableBytes = page.usableBytes) :
    ∀ nextPage, nextPage ∈ (heap.allocateAtHead page rest base tail spec).pages →
    ∀ node, node ∈ nextPage.active ++ nextPage.localFree →
    ∀ cell, cell ∈ (heap.allocateAtHead page rest base tail spec).cells →
      (nextPage.block node).Disjoint (cellRegion cell) := by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := related.pages page pageMember
  have baseMember : base ∈ page.blocks := old.partition.mem_iff.mp (by simp [active])
  intro nextPage nextMember node free cell cellMember
  change nextPage ∈ { page with active := tail } :: rest at nextMember
  change cell ∈ heap.allocatedCell page base spec :: heap.cells at cellMember
  rcases List.mem_cons.mp nextMember with rfl | nextMember
  · have oldFree : node ∈ page.active ++ page.localFree := by
      change node ∈ tail ++ page.localFree at free
      rw [active]
      exact List.mem_cons_of_mem _ free
    rcases List.mem_cons.mp cellMember with rfl | cellMember
    · have nodeBlock : node ∈ page.blocks := old.partition.mem_iff.mp
        (List.mem_append_left _ oldFree)
      have unique : (base :: (tail ++ page.localFree ++ page.allocatedBases heap.cells)).Nodup := by
        simpa only [active, List.cons_append] using old.partition.nodup_iff.mpr old.uniqueBlocks
      have different : node ≠ base := by
        intro same
        subst node
        exact (List.nodup_cons.mp unique).1 (List.mem_append_left _ free)
      simpa only [Page.block, cellRegion, allocatedCell, usable] using
        old.blocksApart node nodeBlock base baseMember different
    · exact related.freeCells page pageMember node oldFree cell cellMember
  · have oldMember : nextPage ∈ heap.pages := by rw [pages]; exact List.mem_cons_of_mem _ nextMember
    rcases List.mem_cons.mp cellMember with rfl | cellMember
    · have nodeBlock : node ∈ nextPage.blocks :=
        (related.pages nextPage oldMember).partition.mem_iff.mp (List.mem_append_left _ free)
      have different : nextPage.id ≠ page.id := by
        have ids := related.pageIds
        rw [pages] at ids
        intro same
        exact (List.nodup_cons.mp ids).1 (List.mem_map.mpr ⟨nextPage, nextMember, same⟩)
      simpa only [cellRegion, allocatedCell, Page.block, usable] using
        related.pagesApart nextPage oldMember page pageMember
            different node nodeBlock base baseMember
    · exact related.freeCells nextPage oldMember node free cell cellMember

end Heap
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
