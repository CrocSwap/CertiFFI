/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExamplePage
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleObjects

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

private theorem tracked_cell (c : Cell (Fin 32 → BitVec 8)) (hc : c ∈ objects)
    (i : Nat) (hi : i < c.spec.request.usableBytes) :
    tracked (c.base + BitVec.ofNat 64 i) := by
  simp only [objects, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals change i < 40 at hi
  · exact block_tracked (by simp [objectAt, page]) hi
  · exact block_tracked (by simp [objectAt, page]) hi
  · exact block_tracked (by simp [objectAt, page]) hi
  all_goals right; simp [InRegion, objectAt, x6Off, x5Off, BitVec.toNat_add]; omega

theorem related : heap.Related (machOf initial reading) where
  cells := cells
  roots := roots
  pages := by simp only [heap, List.mem_singleton]; rintro _ rfl; exact page_ok
  objectIds := by decide +kernel
  objectBases := by decide +kernel
  rootIds := by decide +kernel
  rootLocations := by decide +kernel
  pageIds := by decide
  privateIds := by decide
  objectFresh := by simp [heap, objects, objectAt]
  rootFresh := by simp [heap, incoming, retained, root]
  pageFresh := by simp [heap, page]
  privateFresh := by simp [heap]
  rootAdmitted := by simp [heap, incoming, retained, root, Location.Admitted]
  rootSlot := by simp [heap, incoming, retained, root]
  rootSlotsApart := by simp [heap, incoming, retained, root]
  cellPages := by simp [heap, objects, objectAt, page]
  unpagedPersistent := by simp [heap, objects, objectAt]
  pageMetadata := by simp [heap, page]
  privateBounds := by simp [heap, page, Page.metadata, Region.WellFormed]
  privateApart := by simp [heap]
  cellsApart := by
    intro c hc d hd
    simp only [heap, objects, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> unfold LiveObject.Disjoint <;> decide
  cellsPrivate := by
    intro c hc r hr
    simp only [heap, objects, List.mem_cons, List.not_mem_nil, or_false] at hc hr
    subst r
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> unfold Region.Disjoint <;> decide
  blocksPrivate := by
    intro p hp b hb r hr
    simp only [heap, List.mem_singleton] at hp hr
    subst p r
    rcases in_blocks hb with rfl | rfl | rfl <;> unfold Region.Disjoint <;> decide
  pagesApart := by simp [heap]
  freeCells := by simp [heap, page]
  cellReadable := tracked_cell
  cellWritable := tracked_cell
  privateReadable := by
    simp only [heap, List.mem_singleton]; rintro _ rfl _ hi; exact metadata_tracked hi
  privateWritable := by
    simp only [heap, List.mem_singleton]; rintro _ rfl _ hi; exact metadata_tracked hi

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
