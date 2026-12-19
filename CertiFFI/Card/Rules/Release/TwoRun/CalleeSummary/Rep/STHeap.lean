/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.STHeapDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
/-!
# `Release.TwoRun.CalleeSummary.Rep.STHeap`: the single-threaded heap invariant (Doug D2353(b))

The ported Rep has no multi-threaded phase: a cell is `.raw`, `.initializing`, `.live`,
`.persistent` or `.disposing`, and `Cell.ModeAllowed` admits an owned or borrowed root only to
a `.live` or `.persistent` cell. So the heap relation is already the ST-heap invariant: every
object a caller's Lean value names has `m_rc` single-threaded (`0 < m_rc < 2^31`, `.live`) or
zero (`.persistent`, where reference-count operations are no-ops), never multi-threaded
(`m_rc ≥ 2^31`, negative as `int`). The scalar Rep has no managed child edges (`m_other = 0`),
so the roots are the whole reachable set.

* `Heap.STHeap`, `SArray.Heap.STHeap`: the invariant (the heap relation).
* `STHeap.root_rc`: a cell an owned or borrowed root names has a single-threaded or zero count.
* `STHeap.root_not_mt`: its count is below `2^31` (the MT test is false).
-/
public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit false

universe u
variable {α : Type u}

/-- Under `STHeap`, a cell an owned or borrowed root names is at the root's word and has a
single-threaded or zero count. -/
theorem Heap.STHeap.root_rc {heap : Heap α} {M : Mach} (h : heap.STHeap M) {root : Root}
    (hr : root ∈ heap.roots) {id : ObjectId} (hv : root.value = .object id)
    (hm : root.mode = .owned ∨ root.mode = .borrowed) :
    ∃ cell, cell ∈ heap.cells ∧ cell.id = id ∧ root.location.read M = cell.base ∧
      (Header.singleThreaded (Header.read cell.base M).rc ∨
        Header.persistent (Header.read cell.base M).rc) := by
  have hrr := h.roots root hr
  unfold RootRelated at hrr
  rw [hv] at hrr
  obtain ⟨cell, hc, hid, hloc, hmode⟩ := hrr
  refine ⟨cell, hc, hid, hloc, ?_⟩
  have counts := (h.cells cell hc).counts
  unfold Cell.ModeAllowed at hmode
  unfold Cell.CountsRelated at counts
  cases hph : cell.phase with
  | raw => rw [hph] at hmode; rcases hm with hm | hm <;> rw [hm] at hmode <;> cases hmode
  | initializing =>
      rw [hph] at hmode; rcases hm with hm | hm <;> rw [hm] at hmode <;> cases hmode
  | disposing v =>
      rw [hph] at hmode; rcases hm with hm | hm <;> rw [hm] at hmode <;> cases hmode
  | live v =>
      rw [hph] at counts
      left
      unfold Header.singleThreaded
      rw [counts.1]
      exact ⟨counts.2.1, counts.2.2.1⟩
  | persistent v =>
      rw [hph] at counts
      right
      exact counts.1

/-- Under `STHeap`, a rooted cell's count is not multi-threaded. -/
theorem Heap.STHeap.root_not_mt {heap : Heap α} {M : Mach} (h : heap.STHeap M) {root : Root}
    (hr : root ∈ heap.roots) {id : ObjectId} (hv : root.value = .object id)
    (hm : root.mode = .owned ∨ root.mode = .borrowed) :
    ∃ cell, cell ∈ heap.cells ∧ cell.id = id ∧ root.location.read M = cell.base ∧
      (Header.read cell.base M).rc.toNat < 2^31 := by
  obtain ⟨cell, hc, hid, hloc, hrc⟩ := h.root_rc hr hv hm
  refine ⟨cell, hc, hid, hloc, ?_⟩
  rcases hrc with h1 | h1
  · exact h1.2
  · unfold Header.persistent at h1; rw [h1]; decide

namespace SArray

/-- Under `STHeap`, a cell an owned or borrowed root names is at the root's word and has a
single-threaded or zero count. -/
theorem Heap.STHeap.root_rc {heap : Heap α} {M : Mach} (h : heap.STHeap M) {root : Root}
    (hr : root ∈ heap.geometry.roots) {id : ObjectId} (hv : root.value = .object id)
    (hm : root.mode = .owned ∨ root.mode = .borrowed) :
    ∃ cell, cell ∈ heap.cells ∧ cell.id = id ∧ root.location.read M = cell.base ∧
      (Header.singleThreaded (Header.read cell.base M).rc ∨
        Header.persistent (Header.read cell.base M).rc) := by
  have hrr := h.roots root hr
  unfold RootRelated at hrr
  rw [hv] at hrr
  obtain ⟨cell, hc, hid, hloc, hmode⟩ := hrr
  refine ⟨cell, hc, hid, hloc, ?_⟩
  have counts := (h.cells cell hc).counts
  unfold Cell.ModeAllowed at hmode
  unfold Cell.CountsRelated at counts
  cases hph : cell.phase with
  | raw => rw [hph] at hmode; rcases hm with hm | hm <;> rw [hm] at hmode <;> cases hmode
  | initializing =>
      rw [hph] at hmode; rcases hm with hm | hm <;> rw [hm] at hmode <;> cases hmode
  | disposing v =>
      rw [hph] at hmode; rcases hm with hm | hm <;> rw [hm] at hmode <;> cases hmode
  | live v =>
      rw [hph] at counts
      left
      unfold Header.singleThreaded
      rw [counts.1]
      exact ⟨counts.2.1, counts.2.2.1⟩
  | persistent v =>
      rw [hph] at counts
      right
      exact counts.1

/-- Under `STHeap`, a rooted cell's count is not multi-threaded. -/
theorem Heap.STHeap.root_not_mt {heap : Heap α} {M : Mach} (h : heap.STHeap M) {root : Root}
    (hr : root ∈ heap.geometry.roots) {id : ObjectId} (hv : root.value = .object id)
    (hm : root.mode = .owned ∨ root.mode = .borrowed) :
    ∃ cell, cell ∈ heap.cells ∧ cell.id = id ∧ root.location.read M = cell.base ∧
      (Header.read cell.base M).rc.toNat < 2^31 := by
  obtain ⟨cell, hc, hid, hloc, hrc⟩ := h.root_rc hr hv hm
  refine ⟨cell, hc, hid, hloc, ?_⟩
  rcases hrc with h1 | h1
  · exact h1.2
  · unfold Header.persistent at h1; rw [h1]; decide

end SArray
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
