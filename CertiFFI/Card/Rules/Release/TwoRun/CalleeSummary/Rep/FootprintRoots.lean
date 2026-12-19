/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Heap
/-!
# `CalleeSummary.Rep.FootprintRoots`

Ported from lean-runtime cfc6ef4c `Representation/FootprintRoots.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u
namespace Heap.FootprintRelated





/-- Footprint geometry depends on root identity/location, not ghost modes.
Logical value and ownership preservation must be proved by the enclosing heap. -/
theorem restrict_roots (heap : Heap α) (state : Mach) (old : heap.FootprintRelated state)
    (roots : List Root) (ids : (roots.map Root.id).Nodup)
    (locations : (roots.map Root.location).Nodup)
    (origin : ∀ root, root ∈ roots → ∃ prior, prior ∈ heap.roots ∧
      root.id = prior.id ∧ root.location = prior.location) :
    ({ heap with roots := roots } : Heap α).FootprintRelated state := by
  refine { old with
    rootIds := ids
    rootLocations := locations
    rootFresh := ?_
    rootAdmitted := ?_
    rootSlot := ?_
    rootSlotsApart := ?_ }
  · intro root member
    obtain ⟨prior, hp, sameId, _⟩ := origin root member
    rw [sameId]
    exact old.rootFresh prior hp
  · intro root member
    obtain ⟨prior, hp, _, sameLocation⟩ := origin root member
    rw [sameLocation]
    exact old.rootAdmitted prior hp
  · intro root member address slot
    obtain ⟨prior, hp, _, sameLocation⟩ := origin root member
    exact old.rootSlot prior hp address (sameLocation.symm.trans slot)
  · intro first hf second hs different a b firstSlot secondSlot
    obtain ⟨priorA, ha, idA, locA⟩ := origin first hf
    obtain ⟨priorB, hb, idB, locB⟩ := origin second hs
    exact old.rootSlotsApart priorA ha priorB hb
      (by simpa only [← idA, ← idB] using different) a b
      (locA.symm.trans firstSlot) (locB.symm.trans secondSlot)


end Heap.FootprintRelated
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
