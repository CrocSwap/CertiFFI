/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.AllocationDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Heap
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Object
/-!
# `CalleeSummary.Rep.Allocation`

Ported from lean-runtime cfc6ef4c `Representation/Allocation.lean` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

namespace Heap

theorem allocation_fresh (heap : Heap α) (state : Mach) (related : heap.Related state)
    (page : Page) (rest : List Page) (pages : heap.pages = page :: rest)
    (base : BitVec 64) (tail : List (BitVec 64)) (active : page.active = base :: tail)
    (spec : ScalarCtor α) (usable : spec.request.usableBytes = page.usableBytes)
    (alignment : spec.request.layout.alignment ∣ page.alignment) :
    (heap.allocatedCell page base spec).object.WellFormed ∧
    base.getLsbD 0 = false ∧
    (∀ cell, cell ∈ heap.cells → cell.id ≠ heap.nextObject ∧ cell.base ≠ base) ∧
    (∀ cell, cell ∈ heap.cells → (heap.allocatedCell page base spec).object.Disjoint cell.object) ∧
    (∀ region, region ∈ heap.privateRegions →
      (cellRegion (heap.allocatedCell page base spec)).Disjoint region.region) := by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := related.pages page pageMember
  have activeMember : base ∈ page.active := by rw [active]; exact List.mem_cons_self
  have blockMember : base ∈ page.blocks := old.partition.mem_iff.mp
    (List.mem_append_left _ (List.mem_append_left _ activeMember))
  have geometry := old.geometry base blockMember
  have wf : (LiveObject.mk base spec.request).WellFormed := by
    refine ⟨geometry.1, ?_, ?_⟩
    · exact Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans alignment (Nat.dvd_of_mod_eq_zero geometry.2.2.1))
    · simpa only [Region.WellFormed, Page.block, usable] using geometry.2.2.2
  have clientApart : ∀ cell, cell ∈ heap.cells →
      (heap.allocatedCell page base spec).object.Disjoint cell.object := by
    intro cell member
    have apart := related.freeCells page pageMember base
        (List.mem_append_left _ activeMember) cell member
    simpa only [allocatedCell, Region.Disjoint, Page.block, cellRegion, Cell.object,
      LiveObject.Disjoint, usable] using apart
  refine ⟨wf, geometry.2.1, ?_, clientApart, ?_⟩
  · intro cell member
    refine ⟨Nat.ne_of_lt (related.objectFresh cell member), ?_⟩
    intro same
    have apart := clientApart cell member
    unfold LiveObject.Disjoint allocatedCell Cell.object at apart
    simp only at apart
    rw [same] at apart
    have := spec.request.layout.headerFits
    have := spec.request.fits
    have := cell.spec.request.layout.headerFits
    have := cell.spec.request.fits
    omega
  · intro region member
    simpa only [cellRegion, allocatedCell, Page.block, usable] using
      related.blocksPrivate page pageMember base blockMember region member

theorem allocation_credits (heap : Heap α) (state : Mach) (related : heap.Related state)
    (page : Page) (rest : List Page) (base : BitVec 64) (tail : List (BitVec 64))
        (spec : ScalarCtor α) :
    credits (heap.allocateAtHead page rest base tail spec).roots .storage heap.nextObject = 1 ∧
    credits (heap.allocateAtHead page rest base tail spec).roots .owned heap.nextObject = 0 ∧
    credits (heap.allocateAtHead page rest base tail spec).roots .borrowed heap.nextObject = 0 ∧
    credits (heap.allocateAtHead page rest base tail spec).roots .disposal heap.nextObject = 0 := by
  have noReference : ∀ root, root ∈ heap.roots → root.value ≠ .object heap.nextObject := by
    intro root member reference
    have realization := related.roots root member
    unfold RootRelated at realization
    rw [reference] at realization
    obtain ⟨cell, cellMember, id, _, _⟩ := realization
    exact Nat.ne_of_lt (related.objectFresh cell cellMember) id
  have zero : ∀ mode, credits heap.roots mode heap.nextObject = 0 := by
    intro mode
    unfold credits
    have empty : heap.roots.filter (fun root =>
        decide (root.mode = mode ∧ root.value = .object heap.nextObject)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro root member
      simp only [decide_eq_true_eq]
      exact fun h => noReference root member h.2
    rw [empty]
    rfl
  simp only [allocateAtHead, credits_cons, storageRoot]
  simp [zero]

end Heap

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
