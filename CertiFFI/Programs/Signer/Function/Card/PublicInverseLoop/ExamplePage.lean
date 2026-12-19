/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleHeapDefs

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem in_blocks {x : BitVec 64} (hx : x ∈ page.blocks) :
    x = 0x10000 ∨ x = 0x10040 ∨ x = 0x10080 := by
  simpa [page] using hx

theorem block_tracked {x : BitVec 64} (hx : x ∈ page.blocks)
    {i : Nat} (hi : i < page.usableBytes) : tracked (x + BitVec.ofNat 64 i) := by
  left
  change i < 40 at hi
  rcases in_blocks hx with rfl | rfl | rfl <;> unfold InRegion <;>
    simp [BitVec.toNat_add] <;> omega

theorem metadata_tracked {i : Nat} (hi : i < page.metadataBytes) :
    tracked (page.base + BitVec.ofNat 64 i) := by
  left
  change i < 32 at hi
  change InRegion 0x10000 4096 (0x10100#64 + BitVec.ofNat 64 i)
  unfold InRegion
  simp [BitVec.toNat_add]
  omega

theorem page_ok : page.Related objects heap.permissions (machOf initial reading) where
  metadataFits := by decide
  metadataBounds := by unfold Region.WellFormed; decide
  usableHeader := by decide
  alignmentPositive := by decide
  capacityBound := by decide
  uniqueBlocks := by decide
  partition := .refl _
  activeHead := by decide +kernel
  localHead := by decide +kernel
  used := by decide +kernel
  capacity := by decide +kernel
  activeChain := True.intro
  localChain := True.intro
  geometry := by
    intro b hb
    rcases in_blocks hb with rfl | rfl | rfl <;> unfold Region.WellFormed <;> decide
  blocksApart := by
    intro a ha b hb
    rcases in_blocks ha with rfl | rfl | rfl <;> rcases in_blocks hb with rfl | rfl | rfl <;>
      unfold Region.Disjoint <;> decide
  allocatedClass := by
    intro c hc
    simp only [objects, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  metadataReadable := fun _ h => metadata_tracked h
  metadataWritable := fun _ h => metadata_tracked h
  blockReadable := fun _ hb _ h => block_tracked hb h
  blockWritable := fun _ hb _ h => block_tracked hb h

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
