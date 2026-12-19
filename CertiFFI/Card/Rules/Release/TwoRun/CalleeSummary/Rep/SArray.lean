/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Heap
/-!
# `CalleeSummary.Rep.SArray`: scalar-array (ByteArray) cells and heap

Ported from lean-runtime `Representation/SArray/{Layout,Object,Heap}` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

theorem aligned_contains (bytes : Nat) : bytes ≤ alignedBytes bytes := by
  have remainder := Nat.mod_lt (bytes + 7) (by decide : 0 < 8)
  have divided := Nat.mod_add_div (bytes + 7) 8
  unfold alignedBytes
  omega
theorem aligned_padding (bytes : Nat) : alignedBytes bytes < bytes + 8 := by
  have divided := Nat.mod_add_div (bytes + 7) 8
  unfold alignedBytes
  omega
theorem aligned_multiple (bytes : Nat) : alignedBytes bytes % 8 = 0 := by simp [alignedBytes]
theorem prefix_fits
    (elementSize capacity : Nat) : prefixBytes ≤ alignedRequestBytes elementSize capacity := by
  have contains := aligned_contains (requestedBytes elementSize capacity)
  unfold alignedRequestBytes requestedBytes at *
  omega

namespace Cell
theorem data_fits (cell : Cell α) (size : cell.size ≤ cell.spec.capacity) (offset : Nat)
    (bound : offset < cell.size * cell.spec.elementSize) : prefixBytes
        + offset < cell.spec.request.layout.bytes := by
  have monotone : cell.size * cell.spec.elementSize ≤ cell.spec.elementSize * cell.spec.capacity
      := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right cell.spec.elementSize size
  rw [cell.spec.layout]
  unfold requestedBytes
  omega
theorem exclusive_rc_one (cell : Cell α) (roots : List Root) (state : Mach)
    (related : cell.Related roots state) (exclusive : cell.Exclusive roots) :
        (Header.read cell.base state).rc = 1#32 := by
  obtain ⟨⟨value, phase⟩, owned, borrowed⟩ := exclusive
  have count := related.counts
  simp only [CountsRelated, phase] at count
  apply BitVec.eq_of_toNat_eq
  exact count.1.trans owned

end Cell

namespace Heap

theorem metadata_read (heap : Heap α) (state : Mach) (related : heap.Related state)
    (cell : Cell α) (member : cell ∈ heap.cells) (value : α) (phase : cell.phase = .live value) :
    cell.size ≤ cell.spec.capacity ∧ readLE state.mem (cell.base + 8#64) 8
        = BitVec.ofNat 64 cell.size ∧
      readLE state.mem (cell.base + 16#64) 8 = BitVec.ofNat 64 cell.spec.capacity := by
  simpa only [Cell.MetadataRelated, phase] using (related.cells cell member).metadata

theorem data_permissions (heap : Heap α) (state : Mach) (related : heap.Related state)
    (cell : Cell α) (member : cell ∈ heap.cells) (offset : Nat)
        (bound : offset < cell.size * cell.spec.elementSize) :
    heap.geometry.permissions.readable (cell.dataAddress offset)
        ∧ heap.geometry.permissions.writable (cell.dataAddress offset) := by
  have fits := cell.data_fits (related.cells cell member).metadata.1 offset bound
  have usable := cell.spec.request.fits
  have shadow : cell.footprint ∈ heap.geometry.cells := by
    rw [related.footprintCells]
    exact List.mem_map.mpr ⟨cell, member, rfl⟩
  have hin : prefixBytes + offset < cell.spec.request.usableBytes := by omega
  exact ⟨related.footprint.cellReadable cell.footprint shadow _ hin,
    related.footprint.cellWritable cell.footprint shadow _ hin⟩

end Heap

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
