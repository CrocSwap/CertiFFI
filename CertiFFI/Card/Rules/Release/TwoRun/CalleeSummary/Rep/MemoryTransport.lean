/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Heap
/-!
# `CalleeSummary.Rep.MemoryTransport`

Ported from lean-runtime cfc6ef4c `Representation/MemoryTransport.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u




theorem Header.read_mem_eq (base : BitVec 64) (before after : Mach) (same : after.mem
    = before.mem) :
    Header.read base after = Header.read base before := by
  have reads : ∀ count address, readLE after.mem address count
      = readLE before.mem address count :=
    fun count address => by rw [same]
  simp only [Header.read, reads]



theorem Page.mem_eq (page : Page) (cells : List (Cell α)) (permissions : Permissions)
    (before after : Mach) (old : page.Related cells permissions before) (same : after.mem
        = before.mem) :
    page.Related cells permissions after := by
  have reads : ∀ count address, readLE after.mem address count
      = readLE before.mem address count :=
    fun count address => by rw [same]
  refine {old with
    activeHead := ?_
    localHead := ?_
    used := ?_
    capacity := ?_
    activeChain := ?_
    localChain := ?_}
  · rw [reads]; exact old.activeHead
  · rw [reads]; exact old.localHead
  · rw [reads]; exact old.used
  · rw [reads]; exact old.capacity
  · exact Alloc.FreeChain.transport _ _ _ old.activeChain (fun node _ => reads 8 node)
  · exact Alloc.FreeChain.transport _ _ _ old.localChain (fun node _ => reads 8 node)


/-- Root placement/admission is structural in the common footprint. Unchanged
bytes suffice for its allocator metadata and free-chain reads. -/
theorem Heap.FootprintRelated.mem_eq (heap : Heap α) (before after : Mach)
    (old : heap.FootprintRelated before) (same : after.mem = before.mem) :
    heap.FootprintRelated after :=
  have hp : ∀ page, page ∈ heap.pages → page.Related heap.cells heap.permissions after :=
    fun page member => page.mem_eq heap.cells heap.permissions before after
      (old.pages page member) same
  {old with pages := hp}


/-- Cell representation depends on memory and logical roots, not unrelated
registers/PC. This is a congruence lemma, not an execution assumption. -/
theorem Cell.Related.memory_transport (cell : Cell α) (roots : List Root) (before after : Mach)
    (old : cell.Related roots before) (same : after.mem = before.mem) : cell.Related roots after
        := by
  have header : Header.read cell.base after = Header.read cell.base before := by
    simp only [Header.read, same]
  have payload : cell.payloadBytes after = cell.payloadBytes before := by
    funext offset
    exact congrFun same _
  refine ⟨old.wellFormed, old.nonScalar, ?_, ?_, ?_, ?_, ?_⟩
  · rw [header]; exact old.size
  · rw [header]; exact old.other
  · rw [header]; exact old.tag
  · simpa only [Cell.PayloadRelated, payload] using old.payload
  · simpa only [Cell.CountsRelated, header] using old.counts

theorem Page.Related.memory_transport (page : Page) (cells : List (Cell α))
    (permissions : Permissions) (before after : Mach)
    (old : page.Related cells permissions before) (same : after.mem = before.mem) :
    page.Related cells permissions after :=
  page.mem_eq cells permissions before after old same


end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
