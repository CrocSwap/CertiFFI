/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.AllocationFrame

@[expose] public section
/-! Port of lean-runtime cfc6ef4c Representation/AllocationCells for warm allocation. -/
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
namespace Heap

theorem allocation_old_credits (heap : Heap α) (page : Page) (rest : List Page)
    (base : BitVec 64) (tail : List (BitVec 64)) (spec : ScalarCtor α)
    (mode : RootMode) (id : ObjectId) (different : id ≠ heap.nextObject) :
    credits (heap.allocateAtHead page rest base tail spec).roots mode id =
      credits heap.roots mode id := by
  simp only [allocateAtHead, credits_cons, storageRoot]
  have noValue : Value.object heap.nextObject ≠ .object id := by
    intro equal
    exact different (Value.object.inj equal).symm
  simp only [noValue, and_false, ite_false, Nat.zero_add]

theorem allocation_cells (heap : Heap α) (before after : Mach) (related : heap.Related before)
    (page : Page) (rest : List Page) (pages : heap.pages = page :: rest)
    (base : BitVec 64) (tail : List (BitVec 64)) (active : page.active = base :: tail)
    (spec : ScalarCtor α) (usable : spec.request.usableBytes = page.usableBytes)
    (alignment : spec.request.layout.alignment ∣ page.alignment)
    (effects : AllocationEffects page.base base tail (page.allocated heap.cells).length
        spec.request before after) :
    ∀ cell, cell ∈ (heap.allocateAtHead page rest base tail spec).cells →
      cell.Related (heap.allocateAtHead page rest base tail spec).roots after := by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have free : base ∈ page.active := by rw [active]; exact List.mem_cons_self
  have fresh := heap.allocation_fresh before related page rest pages base tail
      active spec usable alignment
  intro cell member
  change cell ∈ heap.allocatedCell page base spec :: heap.cells at member
  rcases List.mem_cons.mp member with rfl | member
  · have credits := heap.allocation_credits before related page rest base tail spec
    refine ⟨fresh.1, fresh.2.1, effects.size, effects.other, effects.tag, trivial, ?_⟩
    change (Header.read base after).rc = 0#32 ∧ _
    exact ⟨effects.count, credits.1, credits.2.1, credits.2.2.1, credits.2.2.2⟩
  · have old := related.cells cell member
    have bytes := heap.allocation_cell_bytes before after related page pageMember base free tail
      (page.allocated heap.cells).length spec.request effects cell member
    refine ⟨old.wellFormed, old.nonScalar, ?_, ?_, ?_,
      by simpa only [Cell.PayloadRelated, bytes.2] using old.payload, ?_⟩
    · rw [bytes.1]; exact old.size
    · rw [bytes.1]; exact old.other
    · rw [bytes.1]; exact old.tag
    · have credit : ∀ mode,
        credits (heap.allocateAtHead page rest base tail spec).roots mode cell.id =
          credits heap.roots mode cell.id := fun mode =>
        heap.allocation_old_credits page rest base tail spec mode cell.id
          (Nat.ne_of_lt (related.objectFresh cell member))
      unfold Cell.CountsRelated
      rw [bytes.1]
      simp only [credit]
      exact old.counts

theorem allocation_roots (heap : Heap α) (before after : Mach) (related : heap.Related before)
    (page : Page) (rest : List Page) (pages : heap.pages = page :: rest)
    (base : BitVec 64) (tail : List (BitVec 64)) (active : page.active = base :: tail)
    (spec : ScalarCtor α) (usable : spec.request.usableBytes = page.usableBytes)
    (alignment : spec.request.layout.alignment ∣ page.alignment)
    (effects : AllocationEffects page.base base tail (page.allocated heap.cells).length
        spec.request before after)
    (registers : ∀ root, root ∈ heap.roots → ∀ index, root.location = .register index →
      after.gpr.get index = before.gpr.get index) :
    ∀ root, root ∈ (heap.allocateAtHead page rest base tail spec).roots →
      RootRelated (heap.allocateAtHead page rest base tail spec).cells root after := by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := related.pages page pageMember
  have fresh := heap.allocation_fresh before related page rest pages base tail
      active spec usable alignment
  intro root member
  change root ∈ heap.storageRoot :: heap.roots at member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨heap.allocatedCell page base spec, List.mem_cons_self, rfl, effects.result, rfl⟩
  · have rootRead : root.location.read after = root.location.read before := by
      cases location : root.location with
      | register index =>
          exact registers root member index location
      | slot address =>
          obtain ⟨region, regionMember, stack, contains⟩ :=
              related.rootSlot root member address location
          have metadataApart := heap.private_metadata_apart before related page pageMember
            region regionMember (by rw [stack]; exact PrivateKind.noConfusion)
          have headerApart : region.region.Disjoint ⟨base, 8⟩ := by
            have apart := fresh.2.2.2.2 region regionMember
            unfold Region.Disjoint cellRegion allocatedCell at apart
            unfold Region.Disjoint
            simp only at apart ⊢
            have := spec.request.layout.headerFits
            have := spec.request.fits
            omega
          apply effects.frame.read_frame
          · have bounds := related.privateBounds region regionMember
            unfold Region.Contains at contains
            unfold Region.WellFormed at bounds
            simp only at contains
            omega
          · intro write writeMember
            apply Region.disjoint_subregions region.region write _ write _ contains
              ⟨Nat.le_refl _, Nat.le_refl _⟩
            rcases List.mem_cons.mp writeMember with rfl | writeMember
            · exact headerApart
            · have same : write = ⟨page.base + 8#64, 12⟩ := by simpa using writeMember
              subst write
              exact Region.disjoint_subregions region.region page.metadata
                  region.region _ metadataApart
                ⟨Nat.le_refl _, Nat.le_refl _⟩
                (page.metadata.slice_contains old.metadataBounds 8 12 (by decide)
                  (by change 8 + 12 ≤ page.metadataBytes; have := old.metadataFits; omega))
    have realization := related.roots root member
    unfold RootRelated at realization ⊢
    rw [rootRead]
    cases value : root.value with
    | scalar scalar => simpa only [value] using realization
    | object id =>
        rw [value] at realization
        obtain ⟨cell, cellMember, idEq, pointer, mode⟩ := realization
        exact ⟨cell, List.mem_cons_of_mem _ cellMember, idEq, pointer, mode⟩

end Heap
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
