/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.HeapDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Object
/-!
# `CalleeSummary.Rep.Heap`: allocator pages, the global heap relation, its footprint view

Ported from lean-runtime `Representation/{Page,Heap,Footprint}` (D2309). Dropped: the profile
epoch (metadata only) and the LNSym `spatial` projections.
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

namespace Page

theorem conservation (page : Page) (cells : List (Cell α)) (permissions : Permissions)
    (state : Mach) (related : page.Related cells permissions state) :
    (page.allocated cells).length + page.active.length + page.localFree.length
        = page.blocks.length := by
  have length := related.partition.length_eq
  simp only [List.length_append, allocatedBases, List.length_map] at length
  omega

theorem used_bound (page : Page) (cells : List (Cell α)) (permissions : Permissions)
    (state : Mach) (related : page.Related cells permissions state) :
    (readLE state.mem (page.base + 16#64) 4).toNat ≤ page.blocks.length ∧
    (readLE state.mem (page.base + 16#64) 4).toNat < 2^16 := by
  have total := conservation page cells permissions state related
  rw [related.used]
  have := related.capacityBound
  omega

end Page

/-! Global simulation relation for the pilot's sequential scalar-constructor
heap footprint. It accounts for every block of each represented page, every
represented object/root, and disjoint runtime-private areas. This is a relation
to be preserved by executable producers, not an initial-heap producer or a
claim that arbitrary Lean object kinds/OS mappings have been established. -/

namespace Heap

/-- Every existing scalar heap contract projects to the common footprint. -/
theorem FootprintRelated.of_scalar (heap : Heap α) (state : Mach)
    (related : heap.Related state) : heap.FootprintRelated state := by
  exact {
    wellFormed := fun cell member => (related.cells cell member).wellFormed
    pages := related.pages
    objectIds := related.objectIds
    objectBases := related.objectBases
    rootIds := related.rootIds
    rootLocations := related.rootLocations
    pageIds := related.pageIds
    privateIds := related.privateIds
    objectFresh := related.objectFresh
    rootFresh := related.rootFresh
    pageFresh := related.pageFresh
    privateFresh := related.privateFresh
    rootAdmitted := related.rootAdmitted
    rootSlot := related.rootSlot
    rootSlotsApart := related.rootSlotsApart
    cellPages := related.cellPages
    pageMetadata := related.pageMetadata
    privateBounds := related.privateBounds
    privateApart := related.privateApart
    cellsApart := related.cellsApart
    cellsPrivate := related.cellsPrivate
    blocksPrivate := related.blocksPrivate
    pagesApart := related.pagesApart
    freeCells := related.freeCells
    cellReadable := related.cellReadable
    cellWritable := related.cellWritable
    privateReadable := related.privateReadable
    privateWritable := related.privateWritable
  }

end Heap

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
