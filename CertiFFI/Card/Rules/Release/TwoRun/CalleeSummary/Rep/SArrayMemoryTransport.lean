/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.MemoryTransport
/-!
# `CalleeSummary.Rep.SArrayMemoryTransport`

Ported from lean-runtime cfc6ef4c `Representation/SArray/MemoryTransport.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep





/-- Header/metadata reads and salient payload bytes transport a typed sarray.
Unused capacity and allocator padding are not part of its logical value. -/
theorem Cell.memory_transport (cell : Cell α) (roots : List Root) (before after : Mach)
    (old : cell.Related roots before)
    (reads : ∀ offset count, 0 < count → offset + count ≤ cell.spec.request.usableBytes →
      readLE after.mem (cell.base + BitVec.ofNat 64 offset) count =
        readLE before.mem (cell.base + BitVec.ofNat 64 offset) count)
    (bytes : cell.dataBytes after = cell.dataBytes before) : cell.Related roots after := by
  have fits := cell.spec.request.fits
  have prefixBound : 24 ≤ cell.spec.request.layout.bytes
      := by rw [cell.spec.layout]; unfold requestedBytes prefixBytes; omega
  have rc : readLE after.mem cell.base 4 = readLE before.mem cell.base 4 := by
    simpa using reads 0 4 (by decide) (by omega)
  have size := reads 4 2 (by decide) (by omega)
  have other := reads 6 1 (by decide) (by omega)
  have tag := reads 7 1 (by decide) (by omega)
  have header : Header.read cell.base after = Header.read cell.base before
      := by simp only [Header.read, rc, size, other, tag]
  refine {old with header := ?_, metadata := ?_, payload := ?_, counts := ?_}
  · simpa only [Cell.HeaderRelated, header] using old.header
  · have sizeRead := reads 8 8 (by decide) (by omega)
    have capacityRead := reads 16 8 (by decide) (by omega)
    simpa only [Cell.MetadataRelated, sizeRead, capacityRead] using old.metadata
  · simpa only [Cell.PayloadRelated, bytes] using old.payload
  · simpa only [Cell.CountsRelated, header] using old.counts


end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
