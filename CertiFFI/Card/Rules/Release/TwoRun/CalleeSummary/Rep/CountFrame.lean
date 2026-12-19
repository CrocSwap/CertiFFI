/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.CountFrameDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Heap
/-!
# `CalleeSummary.Rep.CountFrame`

Ported from lean-runtime cfc6ef4c `Representation/CountFrame.lean` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

namespace CountStore

theorem count_read {base : BitVec 64} {count : BitVec 32} {before after : Mach}
    (store : CountStore base count before after) :
    readLE after.mem base 4 = count := by
  rw [store.memory]
  exact readLE_writeLE _ _ _ _ store.bounds

theorem byte_frame {base : BitVec 64} {count : BitVec 32} {before after : Mach}
    (store : CountStore base count before after) (address : BitVec 64)
    (outside : address.toNat < base.toNat ∨ base.toNat + 4 ≤ address.toNat) :
    after.mem address = before.mem address := by
  rw [store.memory]
  rcases outside with left | right
  · exact writeLE_out _ _ _ _ (Or.inl left)
  · exact writeLE_out _ _ _ _ (Or.inr right)

theorem read_frame {base : BitVec 64} {count : BitVec 32} {before after : Mach}
    (store : CountStore base count before after) (size : Nat) (address : BitVec 64)
    (bounds : address.toNat + size ≤ 2^64)
    (outside : address.toNat + size ≤ base.toNat ∨ base.toNat + 4 ≤ address.toNat) :
    readLE after.mem address size = readLE before.mem address size := by
  rw [store.memory]
  exact readLE_writeLE_disjoint _ _ _ _ _ _ bounds outside

/-- A slice inside a nonwrapping extent uses its ordinary natural offset. -/
theorem offset_toNat (base : BitVec 64) (bytes offset : Nat)
    (bounds : base.toNat + bytes ≤ 2^64) (inside : offset < bytes) :
    (base + BitVec.ofNat 64 offset).toNat = base.toNat + offset := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem extent_read {base : BitVec 64} {count : BitVec 32} {before after : Mach}
    (store : CountStore base count before after) (region : Region)
    (bounds : region.WellFormed) (apart : region.Disjoint ⟨base, 4⟩)
    (offset size : Nat) (fits : offset + size ≤ region.bytes) (positive : 0 < size) :
    readLE after.mem (region.base + BitVec.ofNat 64 offset) size =
      readLE before.mem (region.base + BitVec.ofNat 64 offset) size := by
  have addr := offset_toNat region.base region.bytes offset bounds (by omega)
  apply store.read_frame
  · rw [addr]; exact Nat.le_trans (by omega) bounds
  · rw [addr]
    unfold Region.Disjoint at apart
    simp only at apart
    omega

theorem payload_frame {base : BitVec 64} {count : BitVec 32} {before after : Mach}
    (store : CountStore base count before after) (cell : Cell α)
    (bounds : cell.object.WellFormed)
    (apart : cell.base = base ∨ (Heap.cellRegion cell).Disjoint ⟨base, 4⟩) :
    cell.payloadBytes after = cell.payloadBytes before := by
  funext offset
  apply store.byte_frame
  have fits := cell.spec.request.fits
  have small := offset.isLt
  have addr := offset_toNat cell.base cell.spec.request.usableBytes (8 + offset.val)
    bounds.2.2 (by omega)
  rw [addr]
  rcases apart with same | disjoint
  · rw [same]; omega
  · unfold Region.Disjoint Heap.cellRegion at disjoint
    simp only at disjoint
    omega

theorem own_slice {base : BitVec 64} {count : BitVec 32} {before after : Mach}
    (store : CountStore base count before after) (bytes offset size : Nat)
    (bounds : base.toNat + bytes ≤ 2^64) (afterCount : 4 ≤ offset)
    (fits : offset + size ≤ bytes) (positive : 0 < size) :
    readLE after.mem (base + BitVec.ofNat 64 offset) size =
      readLE before.mem (base + BitVec.ofNat 64 offset) size := by
  have addr := offset_toNat base bytes offset bounds (by omega)
  apply store.read_frame
  · rw [addr]; omega
  · right; rw [addr]; omega

theorem cell_metadata {base : BitVec 64} {count : BitVec 32} {before after : Mach}
    (store : CountStore base count before after) (cell : Cell α)
    (bounds : cell.object.WellFormed)
    (apart : cell.base = base ∨ (Heap.cellRegion cell).Disjoint ⟨base, 4⟩) :
    (Header.read cell.base after).size = (Header.read cell.base before).size ∧
    (Header.read cell.base after).other = (Header.read cell.base before).other ∧
    (Header.read cell.base after).tag = (Header.read cell.base before).tag := by
  have fits := cell.spec.request.fits
  have header := cell.spec.request.layout.headerFits
  have slice : ∀ offset size, 4 ≤ offset → 0 < size → offset + size ≤ 8 →
      readLE after.mem (cell.base + BitVec.ofNat 64 offset) size =
        readLE before.mem (cell.base + BitVec.ofNat 64 offset) size := by
    intro offset size afterCount positive inside
    rcases apart with same | disjoint
    · rw [same]
      apply store.own_slice cell.spec.request.usableBytes offset size
      · rw [← same]; exact bounds.2.2
      · exact afterCount
      · omega
      · exact positive
    · exact store.extent_read (Heap.cellRegion cell) bounds.2.2 disjoint
        offset size (by change offset + size ≤ cell.spec.request.usableBytes; omega) positive
  exact ⟨slice 4 2 (by decide) (by decide) (by decide),
    slice 6 1 (by decide) (by decide) (by decide),
    slice 7 1 (by decide) (by decide) (by decide)⟩

end CountStore

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
