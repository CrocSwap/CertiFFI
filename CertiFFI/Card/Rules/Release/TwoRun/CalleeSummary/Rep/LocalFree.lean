/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.LocalFreeDefs

public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.ExtentFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Separation
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.RootCredits
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.CountFrame

public section
/-! Port of lean-runtime 6c128c6 Representation/LocalFree (+ LocalFreeEffects) for the cold
release fast path (D2309 C3): consuming the unique owned root of a live cell and returning its
block to the page's local free list preserves the heap relation, from concrete byte effects.
Unlike the source (a `.disposing` cell and its `.disposal` ticket), the target here is `.live`
with one owned credit and no borrow, as `DecRef.Spec.Entry` states. -/
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true

theorem LocalFreeEffects.apart_writes (page base : BitVec 64) (region : Region) (metadataBytes :
    Nat)
    (bounds : page.toNat + metadataBytes ≤ 2^64) (fits : 32 ≤ metadataBytes)
    (headerApart : region.Disjoint ⟨base, 8⟩) (metadataApart : region.Disjoint ⟨page,
        metadataBytes⟩) :
    ∀ write, write ∈ [Region.mk base 8, ⟨page + 16#64, 4⟩, ⟨page + 24#64, 8⟩] → region.Disjoint
        write := by
  intro write member
  rcases List.mem_cons.mp member with rfl | member
  · exact headerApart
  · rcases List.mem_cons.mp member with rfl | member
    · exact Region.disjoint_subregions region ⟨page, metadataBytes⟩ region _ metadataApart
        ⟨Nat.le_refl _, Nat.le_refl _⟩
        ((Region.mk page metadataBytes).slice_contains bounds 16 4 (by decide) (show 16 + 4 ≤
            metadataBytes by omega))
    · have same : write = ⟨page + 24#64, 8⟩ := by simpa using member
      subst write
      exact Region.disjoint_subregions region ⟨page, metadataBytes⟩ region _ metadataApart
        ⟨Nat.le_refl _, Nat.le_refl _⟩
        ((Region.mk page metadataBytes).slice_contains bounds 24 8 (by decide) (show 24 + 8 ≤
            metadataBytes by omega))

theorem LocalFreeEffects.metadata_read {page base localNext : BitVec 64} {remaining : Nat} {before
    after : Mach}
    (effects : LocalFreeEffects page base localNext remaining before after)
    (bytes : Nat) (bounds : page.toNat + bytes ≤ 2^64) (fits : 32 ≤ bytes)
    (apart : (Region.mk page bytes).Disjoint ⟨base, 8⟩)
    (offset size : Nat) (positive : 0 < size) (within : offset + size ≤ bytes)
    (awayUsed : offset + size ≤ 16 ∨ 20 ≤ offset) (awayLocal : offset + size ≤ 24 ∨ 32 ≤ offset) :
    readLE after.mem (page + BitVec.ofNat 64 offset) size =
      readLE before.mem (page + BitVec.ofNat 64 offset) size := by
  have address := CountStore.offset_toNat page bytes offset bounds (by omega)
  have p16 := CountStore.offset_toNat page bytes 16 bounds (by omega)
  have p24 := CountStore.offset_toNat page bytes 24 bounds (by omega)
  apply MemoryFrame.read_frame _ before after effects.frame _ size
  · rw [address]; omega
  · intro write member
    rcases List.mem_cons.mp member with rfl | member
    · exact Region.disjoint_subregions ⟨page, bytes⟩ ⟨base, 8⟩ _ _ apart
        ((Region.mk page bytes).slice_contains bounds offset size positive within) ⟨Nat.le_refl _,
            Nat.le_refl _⟩
    · rcases List.mem_cons.mp member with rfl | member
      · unfold Region.Disjoint
        simp only
        rw [address, p16]
        omega
      · have same : write = ⟨page + 24#64, 8⟩ := by simpa using member
        subst write
        unfold Region.Disjoint
        simp only
        rw [address, p24]
        omega

namespace Heap

/-- A live cell with one owned credit (the owner) and no borrow has no other owned or
borrowed root. -/
theorem live_tail_zero (target : Cell α) (owner : Root) (tail : List Root)
    (owned : owner.mode = .owned) (reference : owner.value = .object target.id)
    (unique : credits (owner :: tail) .owned target.id = 1)
    (noBorrows : credits (owner :: tail) .borrowed target.id = 0) :
    ∀ mode, (mode = .owned ∨ mode = .borrowed) → credits tail mode target.id = 0 := by
  intro mode hm
  have e1 := credits_owned_cons owner tail target.id target.id owned reference .owned
  have e2 := credits_owned_cons owner tail target.id target.id owned reference .borrowed
  simp at e1 e2
  rcases hm with rfl | rfl <;> omega

theorem local_free_other_credits (owner : Root) (tail : List Root) (target id : ObjectId)
    (reference : owner.value = .object target) (different : id ≠ target) (mode : RootMode) :
    credits tail mode id = credits (owner :: tail) mode id := by
  have unequal : Value.object target ≠ .object id := fun equal => different (Value.object.inj
      equal).symm
  simp only [credits_cons, reference, unequal, and_false, ite_false, Nat.zero_add]

theorem local_free_cell_apart (heap : Heap α) (state : Mach) (related : heap.Related state)
    (page : Page) (pageMember : page ∈ heap.pages) (target : Cell α) (targetMember : target ∈
        heap.cells)
    (cell : Cell α) (member : cell ∈ heap.cells) (different : cell.base ≠ target.base) :
    (cellRegion cell).Disjoint ⟨target.base, 8⟩ ∧ (cellRegion cell).Disjoint page.metadata := by
  have separation : (cellRegion cell).Disjoint (cellRegion target) :=
    related.cellsApart cell member target targetMember different
  have headerContains : (cellRegion target).Contains ⟨target.base, 8⟩ := by
    unfold Region.Contains cellRegion
    simp only
    have := target.spec.request.fits
    have := target.spec.request.layout.headerFits
    omega
  refine ⟨Region.disjoint_subregions _ _ _ _ separation
    ⟨Nat.le_refl _, Nat.le_refl _⟩ headerContains, ?_⟩
  obtain ⟨metadata, metadataMember, _, same⟩ := related.pageMetadata page pageMember
  rw [← same]
  exact related.cellsPrivate cell member metadata metadataMember

theorem local_free_slot_apart (heap : Heap α) (state : Mach) (related : heap.Related state)
    (page : Page) (pageMember : page ∈ heap.pages) (target : Cell α) (targetMember : target ∈
        heap.cells)
    (root : Root) (rootMember : root ∈ heap.roots) (address : BitVec 64) (location : root.location
        = .slot address) :
    (Region.mk address 8).Disjoint ⟨target.base, 8⟩ ∧ (Region.mk address 8).Disjoint
        page.metadata := by
  obtain ⟨stack, member, kind, contains⟩ := related.rootSlot root rootMember address location
  have headerContains : (cellRegion target).Contains ⟨target.base, 8⟩ := by
    unfold Region.Contains cellRegion
    simp only
    have := target.spec.request.fits
    have := target.spec.request.layout.headerFits
    omega
  refine ⟨Region.disjoint_subregions stack.region (cellRegion target) _ _
    (related.cellsPrivate target targetMember stack member).symm contains headerContains, ?_⟩
  exact Region.disjoint_subregions stack.region page.metadata _ _
    (heap.private_metadata_apart state related page pageMember stack member (by rw [kind]; exact
        PrivateKind.noConfusion))
    contains ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem local_free_cells_roots (heap : Heap α) (before after : Mach) (related : heap.Related before)
    (page : Page) (pageMember : page ∈ heap.pages) (target : Cell α) (rest : List (Cell α))
    (cells : heap.cells = target :: rest) (value : α) (phase : target.phase = .live value)
    (owner : Root) (tail : List Root) (roots : heap.roots = owner :: tail)
    (owned : owner.mode = .owned)
    (unique : credits heap.roots .owned target.id = 1)
    (noBorrows : credits heap.roots .borrowed target.id = 0) (reference : owner.value = .object
        target.id)
    (effects : LocalFreeEffects page.base target.base (page.localFree.headD 0#64) (page.allocated
        rest).length before after)
    (registers : ∀ root, root ∈ tail → ∀ index, root.location = .register index →
      after.gpr.get index = before.gpr.get index) :
    (∀ cell, cell ∈ rest → cell.Related tail after) ∧
    (∀ root, root ∈ tail → RootRelated rest root after) := by
  have targetMember : target ∈ heap.cells := by rw [cells]; exact List.mem_cons_self
  have restMember : ∀ cell, cell ∈ rest → cell ∈ heap.cells := by
    intro cell member; rw [cells]; exact List.mem_cons_of_mem _ member
  have tailMember : ∀ root, root ∈ tail → root ∈ heap.roots := by
    intro root member; rw [roots]; exact List.mem_cons_of_mem _ member
  have zero := live_tail_zero target owner tail owned reference (roots ▸ unique) (roots ▸ noBorrows)
  have pageOld := related.pages page pageMember
  have rootRead : ∀ root, root ∈ tail → root.location.read after = root.location.read before := by
    intro root member
    cases location : root.location with
    | register index => exact registers root member index location
    | slot address =>
        have admitted := related.rootAdmitted root (tailMember root member)
        rw [location] at admitted
        have apart := heap.local_free_slot_apart before related page pageMember target targetMember
          root (tailMember root member) address location
        exact MemoryFrame.read_frame _ before after effects.frame address 8 admitted.1
          (LocalFreeEffects.apart_writes page.base target.base _ page.metadataBytes
              pageOld.metadataBounds
            pageOld.metadataFits apart.1 apart.2)
  constructor
  · intro cell member
    have old := related.cells cell (restMember cell member)
    have different : cell.id ≠ target.id := by
      have ids := related.objectIds
      rw [cells] at ids
      intro same
      exact (List.nodup_cons.mp ids).1 (List.mem_map.mpr ⟨cell, member, same⟩)
    have differentBase : cell.base ≠ target.base := by
      have bases := related.objectBases
      rw [cells] at bases
      intro same
      exact (List.nodup_cons.mp bases).1 (List.mem_map.mpr ⟨cell, member, same⟩)
    have apart := heap.local_free_cell_apart before related page pageMember target targetMember
      cell (restMember cell member) differentBase
    have bytes := effects.frame.cell_bytes cell old.wellFormed
      (LocalFreeEffects.apart_writes page.base target.base _ page.metadataBytes
          pageOld.metadataBounds
        pageOld.metadataFits apart.1 apart.2)
    have credit : ∀ mode, credits tail mode cell.id = credits heap.roots mode cell.id := by
      intro mode
      rw [roots]
      exact local_free_other_credits owner tail target.id cell.id reference different mode
    refine ⟨old.wellFormed, old.nonScalar, ?_, ?_, ?_, by simpa only [Cell.PayloadRelated, bytes.2]
        using old.payload, ?_⟩
    · rw [bytes.1]; exact old.size
    · rw [bytes.1]; exact old.other
    · rw [bytes.1]; exact old.tag
    · unfold Cell.CountsRelated
      rw [bytes.1]
      simp only [credit]
      exact old.counts
  · intro root member
    have old := related.roots root (tailMember root member)
    unfold RootRelated at old ⊢
    rw [rootRead root member]
    cases rootValue : root.value with
    | scalar scalar => simpa only [rootValue] using old
    | object id =>
        rw [rootValue] at old
        obtain ⟨cell, cellMember, sameId, pointer, mode⟩ := old
        rw [cells] at cellMember
        rcases List.mem_cons.mp cellMember with equal | cellMember
        · subst cell
          have positive := credits_pos_of_member tail root member root.mode target.id rfl
            (rootValue.trans (congrArg Value.object sameId.symm))
          simp only [Cell.ModeAllowed, phase] at mode
          rw [zero root.mode mode] at positive
          omega
        · exact ⟨cell, cellMember, sameId, pointer, mode⟩

theorem local_free_chain_read (heap : Heap α) (before after : Mach) (related : heap.Related before)
    (page : Page) (pageMember : page ∈ heap.pages) (target : Cell α) (targetMember : target ∈
        heap.cells)
    (remaining : Nat) (effects : LocalFreeEffects page.base target.base (page.localFree.headD 0#64)
        remaining before after)
    (other : Page) (otherMember : other ∈ heap.pages) (node : BitVec 64) (free : node ∈
        other.active ++ other.localFree) :
    readLE after.mem node 8 = readLE before.mem node 8 := by
  have selected := related.pages page pageMember
  have old := related.pages other otherMember
  have nodeMember : node ∈ other.blocks := old.partition.mem_iff.mp (List.mem_append_left _ free)
  have headerContains : (cellRegion target).Contains ⟨target.base, 8⟩ := by
    unfold Region.Contains cellRegion
    simp only
    have := target.spec.request.fits
    have := target.spec.request.layout.headerFits
    omega
  have headerApart := Region.disjoint_subregions _ _ _ _ (related.freeCells other otherMember node
      free target targetMember)
    ⟨Nat.le_refl _, Nat.le_refl _⟩ headerContains
  obtain ⟨metadata, metadataMember, _, metadataEq⟩ := related.pageMetadata page pageMember
  have metadataApart := related.blocksPrivate other otherMember node nodeMember metadata
      metadataMember
  rw [metadataEq] at metadataApart
  have result := effects.frame.extent_read (other.block node) (old.geometry node nodeMember).2.2.2
    (LocalFreeEffects.apart_writes page.base target.base _ page.metadataBytes
        selected.metadataBounds
      selected.metadataFits headerApart metadataApart)
    0 8 (by decide) (show 0 + 8 ≤ other.usableBytes by exact old.usableHeader)
  simpa only [Page.block, BitVec.add_zero] using result

theorem local_free_selected_page (heap : Heap α) (before after : Mach) (related : heap.Related
    before)
    (page : Page) (pageMember : page ∈ heap.pages) (target : Cell α) (rest : List (Cell α))
    (cells : heap.cells = target :: rest) (onPage : target.page = some page.id)
    (effects : LocalFreeEffects page.base target.base (page.localFree.headD 0#64) (page.allocated
        rest).length before after) :
    ({page with localFree := target.base :: page.localFree} : Page).Related rest heap.permissions
        after := by
  have targetMember : target ∈ heap.cells := by rw [cells]; exact List.mem_cons_self
  have old := related.pages page pageMember
  have allocated : page.allocated heap.cells = target :: page.allocated rest := by
    simp [Page.allocated, cells, onPage]
  obtain ⟨metadata, metadataMember, _, metadataEq⟩ := related.pageMetadata page pageMember
  have targetApart := related.cellsPrivate target targetMember metadata metadataMember
  rw [metadataEq] at targetApart
  have headerContains : (cellRegion target).Contains ⟨target.base, 8⟩ := by
    unfold Region.Contains cellRegion
    simp only
    have := target.spec.request.fits
    have := target.spec.request.layout.headerFits
    omega
  have headerApart := Region.disjoint_subregions page.metadata (cellRegion target) page.metadata _
    targetApart.symm ⟨Nat.le_refl _, Nat.le_refl _⟩ headerContains
  have metaRead := effects.metadata_read page.metadataBytes old.metadataBounds old.metadataFits
      headerApart
  have freeRead := heap.local_free_chain_read before after related page pageMember target
      targetMember _ effects page pageMember
  refine { old with
    partition := ?_
    activeHead := ?_
    localHead := effects.head
    used := ?_
    capacity := ?_
    activeChain := ?_
    localChain := ?_
    allocatedClass := ?_ }
  · have partition := old.partition
    simp only [Page.allocatedBases, allocated, List.map_cons] at partition
    change List.Perm (page.active ++ (target.base :: page.localFree) ++ page.allocatedBases rest)
        page.blocks
    have move : List.Perm (page.active ++ (target.base :: (page.localFree ++ page.allocatedBases
        rest)))
        (page.active ++ (page.localFree ++ target.base :: page.allocatedBases rest)) :=
      List.Perm.append_left page.active List.perm_middle.symm
    apply List.Perm.trans _ partition
    simpa only [Page.allocatedBases, List.append_assoc, List.cons_append] using move
  · rw [metaRead 8 8 (by decide) (by have := old.metadataFits; omega) (Or.inl (by decide)) (Or.inl
      (by decide))]
    exact old.activeHead
  · simpa only [Page.allocated] using effects.used
  · rw [metaRead 20 2 (by decide) (by have := old.metadataFits; omega) (Or.inr (by decide)) (Or.inl
      (by decide))]
    exact old.capacity
  · exact Alloc.FreeChain.transport _ _ _ old.activeChain (fun node member => freeRead node
      (List.mem_append_left _ member))
  · exact ⟨effects.link, Alloc.FreeChain.transport _ _ _ old.localChain
      (fun node member => freeRead node (List.mem_append_right _ member))⟩
  · intro cell member samePage
    apply old.allocatedClass cell
    · rw [cells]; exact List.mem_cons_of_mem _ member
    · exact samePage

theorem local_free_other_page (heap : Heap α) (before after : Mach) (related : heap.Related before)
    (page : Page) (restPages : List Page) (pages : heap.pages = page :: restPages)
    (target : Cell α) (restCells : List (Cell α)) (cells : heap.cells = target :: restCells)
    (onPage : target.page = some page.id) (remaining : Nat)
    (effects : LocalFreeEffects page.base target.base (page.localFree.headD 0#64) remaining before
        after)
    (other : Page) (member : other ∈ restPages) : other.Related restCells heap.permissions after :=
        by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have otherMember : other ∈ heap.pages := by rw [pages]; exact List.mem_cons_of_mem _ member
  have targetMember : target ∈ heap.cells := by rw [cells]; exact List.mem_cons_self
  have selected := related.pages page pageMember
  have old := related.pages other otherMember
  have different : other.id ≠ page.id := by
    have ids := related.pageIds
    rw [pages] at ids
    intro same
    exact (List.nodup_cons.mp ids).1 (List.mem_map.mpr ⟨other, member, same⟩)
  have allocated : other.allocated heap.cells = other.allocated restCells := by
    simp [Page.allocated, cells, onPage, different.symm]
  obtain ⟨metadata, metadataMember, _, metadataEq⟩ := related.pageMetadata other otherMember
  have targetApart := related.cellsPrivate target targetMember metadata metadataMember
  rw [metadataEq] at targetApart
  have headerContains : (cellRegion target).Contains ⟨target.base, 8⟩ := by
    unfold Region.Contains cellRegion
    simp only
    have := target.spec.request.fits
    have := target.spec.request.layout.headerFits
    omega
  have headerApart := Region.disjoint_subregions other.metadata (cellRegion target) other.metadata _
    targetApart.symm ⟨Nat.le_refl _, Nat.le_refl _⟩ headerContains
  have metadataApart := heap.page_metadata_apart before related other otherMember page pageMember
      different
  have metaRead := effects.frame.extent_read other.metadata old.metadataBounds
    (LocalFreeEffects.apart_writes page.base target.base _ page.metadataBytes
        selected.metadataBounds
      selected.metadataFits headerApart metadataApart)
  simp only [Page.metadata] at metaRead
  have freeRead := heap.local_free_chain_read before after related page pageMember target
      targetMember
    remaining effects other otherMember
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
  · rw [metaRead 8 8 (by decide) (by have := old.metadataFits; omega)]; exact old.activeHead
  · rw [metaRead 24 8 (by decide) (by have := old.metadataFits; omega)]; exact old.localHead
  · rw [metaRead 16 4 (by decide) (by have := old.metadataFits; omega), ← allocated]; exact old.used
  · rw [metaRead 20 2 (by decide) (by have := old.metadataFits; omega)]; exact old.capacity
  · exact Alloc.FreeChain.transport _ _ _ old.activeChain (fun node h => freeRead node
      (List.mem_append_left _ h))
  · exact Alloc.FreeChain.transport _ _ _ old.localChain (fun node h => freeRead node
      (List.mem_append_right _ h))
  · intro cell cellMember samePage
    apply old.allocatedClass cell
    · rw [cells]; exact List.mem_cons_of_mem _ cellMember
    · exact samePage

theorem local_free_free_cells (heap : Heap α) (state : Mach) (related : heap.Related state)
    (page : Page) (restPages : List Page) (pages : heap.pages = page :: restPages)
    (target : Cell α) (restCells : List (Cell α)) (cells : heap.cells = target :: restCells)
    (onPage : target.page = some page.id) (tailRoots : List Root) :
    ∀ p, p ∈ (heap.freeLocalHead page restPages target restCells tailRoots).pages →
      ∀ node, node ∈ p.active ++ p.localFree → ∀ cell, cell ∈ restCells →
        (p.block node).Disjoint (cellRegion cell) := by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have targetMember : target ∈ heap.cells := by rw [cells]; exact List.mem_cons_self
  have restMember : ∀ cell, cell ∈ restCells → cell ∈ heap.cells := by
    intro cell member; rw [cells]; exact List.mem_cons_of_mem _ member
  have usable := ((related.pages page pageMember).allocatedClass target targetMember onPage).1
  intro p member node free cell cellMember
  change p ∈ {page with localFree := target.base :: page.localFree} :: restPages at member
  rcases List.mem_cons.mp member with rfl | member
  · change node ∈ page.active ++ target.base :: page.localFree at free
    rcases List.mem_append.mp free with active | localMember
    · exact related.freeCells page pageMember node (List.mem_append_left _ active) cell (restMember
        cell cellMember)
    · rcases List.mem_cons.mp localMember with rfl | localMember
      · have different : target.base ≠ cell.base := by
          have bases := related.objectBases
          rw [cells] at bases
          intro same
          exact (List.nodup_cons.mp bases).1 (List.mem_map.mpr ⟨cell, cellMember, same.symm⟩)
        have apart : (cellRegion target).Disjoint (cellRegion cell) :=
          related.cellsApart target targetMember cell (restMember cell cellMember) different
        simpa only [cellRegion, Page.block, usable] using apart
      · exact related.freeCells page pageMember node (List.mem_append_right _ localMember) cell
          (restMember cell cellMember)
  · have oldMember : p ∈ heap.pages := by rw [pages]; exact List.mem_cons_of_mem _ member
    exact related.freeCells p oldMember node free cell (restMember cell cellMember)

/-- Consume a disposal ticket and return its cell to localFree from concrete
effects. Every retained object/root/page and global separation fact is derived. -/
theorem local_free_preserves (heap : Heap α) (before after : Mach) (related : heap.Related before)
    (page : Page) (restPages : List Page) (pages : heap.pages = page :: restPages)
    (target : Cell α) (restCells : List (Cell α)) (cells : heap.cells = target :: restCells)
    (onPage : target.page = some page.id) (value : α) (phase : target.phase = .live value)
    (owner : Root) (tail : List Root) (roots : heap.roots = owner :: tail)
    (owned : owner.mode = .owned)
    (unique : credits heap.roots .owned target.id = 1)
    (noBorrows : credits heap.roots .borrowed target.id = 0) (reference : owner.value = .object
        target.id)
    (effects : LocalFreeEffects page.base target.base (page.localFree.headD 0#64) (page.allocated
        restCells).length before after)
    (registers : ∀ root, root ∈ tail → ∀ index, root.location = .register index →
      after.gpr.get index = before.gpr.get index) :
    (heap.freeLocalHead page restPages target restCells tail).Related after := by
  have pageMember : page ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have cellsMember : ∀ cell, cell ∈ restCells → cell ∈ heap.cells := by
    intro cell h; rw [cells]; exact List.mem_cons_of_mem _ h
  have rootsMember : ∀ root, root ∈ tail → root ∈ heap.roots := by
    intro root h; rw [roots]; exact List.mem_cons_of_mem _ h
  have pagesMember : ∀ p, p ∈ restPages → p ∈ heap.pages := by
    intro p h; rw [pages]; exact List.mem_cons_of_mem _ h
  have parts := heap.local_free_cells_roots before after related page pageMember target restCells
      cells
    value phase owner tail roots owned unique noBorrows reference effects registers
  refine {
    cells := parts.1
    roots := parts.2
    pages := ?_
    objectIds := ?_
    objectBases := ?_
    rootIds := ?_
    rootLocations := ?_
    pageIds := ?_
    privateIds := related.privateIds
    objectFresh := fun cell member => related.objectFresh cell (cellsMember cell member)
    rootFresh := fun root member => related.rootFresh root (rootsMember root member)
    pageFresh := ?_
    privateFresh := related.privateFresh
    rootAdmitted := fun root member => related.rootAdmitted root (rootsMember root member)
    rootSlot := fun root member => related.rootSlot root (rootsMember root member)
    rootSlotsApart := fun first hf second hs => related.rootSlotsApart first (rootsMember first hf)
        second (rootsMember second hs)
    cellPages := ?_
    unpagedPersistent := fun cell member => related.unpagedPersistent cell (cellsMember cell member)
    pageMetadata := ?_
    privateBounds := related.privateBounds
    privateApart := related.privateApart
    cellsApart := fun first hf second hs => related.cellsApart first (cellsMember first hf) second
        (cellsMember second hs)
    cellsPrivate := fun cell member => related.cellsPrivate cell (cellsMember cell member)
    blocksPrivate := ?_
    pagesApart := ?_
    freeCells := heap.local_free_free_cells before related page restPages pages target restCells
        cells onPage tail
    cellReadable := fun cell member => related.cellReadable cell (cellsMember cell member)
    cellWritable := fun cell member => related.cellWritable cell (cellsMember cell member)
    privateReadable := related.privateReadable
    privateWritable := related.privateWritable }
  · intro p member
    change p ∈ {page with localFree := target.base :: page.localFree} :: restPages at member
    rcases List.mem_cons.mp member with rfl | member
    · exact heap.local_free_selected_page before after related page pageMember target restCells
        cells onPage effects
    · exact heap.local_free_other_page before after related page restPages pages target restCells
        cells onPage _ effects p member
  · have old := related.objectIds
    rw [cells] at old
    exact (List.nodup_cons.mp old).2
  · have old := related.objectBases
    rw [cells] at old
    exact (List.nodup_cons.mp old).2
  · have old := related.rootIds
    rw [roots] at old
    exact (List.nodup_cons.mp old).2
  · have old := related.rootLocations
    rw [roots] at old
    exact (List.nodup_cons.mp old).2
  · have old := related.pageIds
    rw [pages] at old
    exact old
  · intro p member
    change p ∈ {page with localFree := target.base :: page.localFree} :: restPages at member
    rcases List.mem_cons.mp member with rfl | member
    · exact related.pageFresh page pageMember
    · exact related.pageFresh p (pagesMember p member)
  · intro cell member id samePage
    obtain ⟨p, member, sameId⟩ := related.cellPages cell (cellsMember cell member) id samePage
    rw [pages] at member
    rcases List.mem_cons.mp member with same | member
    · subst p
      exact ⟨{page with localFree := target.base :: page.localFree}, List.mem_cons_self, sameId⟩
    · exact ⟨p, List.mem_cons_of_mem _ member, sameId⟩
  · intro p member
    change p ∈ {page with localFree := target.base :: page.localFree} :: restPages at member
    rcases List.mem_cons.mp member with rfl | member
    · exact related.pageMetadata page pageMember
    · exact related.pageMetadata p (pagesMember p member)
  · intro p member node nodeMember region regionMember
    change p ∈ {page with localFree := target.base :: page.localFree} :: restPages at member
    rcases List.mem_cons.mp member with rfl | member
    · exact related.blocksPrivate page pageMember node nodeMember region regionMember
    · exact related.blocksPrivate p (pagesMember p member) node nodeMember region regionMember
  · intro first hf second hs different a ha b hb
    change first ∈ {page with localFree := target.base :: page.localFree} :: restPages at hf
    change second ∈ {page with localFree := target.base :: page.localFree} :: restPages at hs
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact related.pagesApart page pageMember page pageMember different a ha b hb
      · exact related.pagesApart page pageMember second (pagesMember second hs) different a ha b hb
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact related.pagesApart first (pagesMember first hf) page pageMember different a ha b hb
      · exact related.pagesApart first (pagesMember first hf) second (pagesMember second hs)
          different a ha b hb

end Heap

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
