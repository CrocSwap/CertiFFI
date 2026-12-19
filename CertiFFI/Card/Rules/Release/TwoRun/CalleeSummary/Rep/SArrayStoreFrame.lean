/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayMemoryTransport
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.FootprintRootFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.ExtentFrame
/-!
# `CalleeSummary.Rep.SArrayStoreFrame`

Ported from lean-runtime cfc6ef4c `Representation/SArray/StoreFrame.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep





theorem Cell.store_frame (cell : Cell α) (roots : List Root) (before after : Mach)
    (old : cell.Related roots before)
    (count : Nat) (address : BitVec 64) (bits : BitVec (count * 8))
        (store : StoreEffect count address bits before after)
    (apart : (Rep.Heap.cellRegion cell.footprint).Disjoint ⟨address,
        count⟩) : cell.Related roots after := by
  have bounds := old.wellFormed.2.2
  change cell.base.toNat + cell.spec.request.usableBytes ≤ 2^64 at bounds
  apply cell.memory_transport roots before after old
  · intro offset size positive fits
    exact store.extent_read
        (Rep.Heap.cellRegion cell.footprint) bounds apart offset size positive fits
  · funext offset
    change after.mem (cell.dataAddress offset.val) = before.mem (cell.dataAddress offset.val)
    apply store.extent_byte (Rep.Heap.cellRegion cell.footprint) apart
    have dataFits := cell.data_fits old.metadata.1 offset.val offset.isLt
    have usable := cell.spec.request.fits
    have addr := CountStore.offset_toNat cell.base cell.spec.request.usableBytes (prefixBytes
        + offset.val) bounds (by omega)
    unfold InRegion Cell.dataAddress Rep.Heap.cellRegion Cell.footprint
    simp only
    rw [addr]
    omega


/-- Stores contained in raw storage preserve the full typed heap. No payload
or header is yet committed; other arrays and every physical root are framed. -/
theorem Heap.raw_store (heap : Heap α) (before after : Mach) (old : heap.Related before)
    (target : Cell α) (targetMember : target ∈ heap.cells) (raw : target.phase = .raw)
    (count : Nat) (address : BitVec 64) (bits : BitVec (count * 8))
        (store : StoreEffect count address bits before after)
    (contains : (Rep.Heap.cellRegion target.footprint).Contains ⟨address, count⟩)
    (registers : ∀ root, root ∈ heap.geometry.roots → ∀ reg, root.location = .register reg →
      after.gpr.get reg = before.gpr.get reg) : heap.Related after := by
  have shadow : ∀ cell, cell ∈ heap.cells → cell.footprint ∈ heap.geometry.cells := by
    intro cell member
    rw [old.footprintCells]
    exact List.mem_map.mpr ⟨cell, member, rfl⟩
  have bases : (heap.cells.map Cell.base).Nodup := by
    have h := old.footprint.objectBases
    rw [old.footprintCells, List.map_map] at h
    exact h
  have rootWords := old.footprint.store_root_words heap.geometry before after target.footprint
      (shadow target targetMember)
    count address bits store contains registers
  refine {
    footprintCells := old.footprintCells
    footprint := old.footprint.store_cell heap.geometry before after target.footprint
        (shadow target targetMember) count address bits store contains
    cells := ?_
    roots := ?_
    unpagedPersistent := old.unpagedPersistent}
  · intro cell member
    by_cases equal : cell = target
    · subst cell
      have prior := old.cells target targetMember
      refine {prior with header := ?_, metadata := ?_, payload := ?_, counts := ?_}
      · simp only [Cell.HeaderRelated, raw]
      · simpa only [Cell.MetadataRelated, raw] using prior.metadata
      · simp only [Cell.PayloadRelated, raw]
      · simpa only [Cell.CountsRelated, raw] using prior.counts
    · have different : cell.base ≠ target.base := by
        intro same
        exact equal
            (eq_of_nodup_keys Cell.base heap.cells bases cell target member targetMember same)
      have apart := old.footprint.cellsApart cell.footprint (shadow cell member) target.footprint
          (shadow target targetMember) different
      change (Rep.Heap.cellRegion cell.footprint).Disjoint
          (Rep.Heap.cellRegion target.footprint) at apart
      apply cell.store_frame heap.geometry.roots before after
          (old.cells cell member) count address bits store
      exact Region.disjoint_subregions _ _ _ _ apart ⟨Nat.le_refl _, Nat.le_refl _⟩ contains
  · intro root member
    have prior := old.roots root member
    unfold RootRelated at prior ⊢
    rw [rootWords root member]
    exact prior


end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
