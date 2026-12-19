/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayMemoryTransport
/-!
# `CalleeSummary.Rep.SArrayMemoryFrame`

Ported from lean-runtime cfc6ef4c `Representation/SArray/MemoryFrame.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep





theorem Heap.mem_eq_frame (heap : Heap α) (before after : Mach) (old : heap.Related before)
    (same : after.mem = before.mem)
    (words : ∀ root, root ∈ heap.geometry.roots → root.location.read after
        = root.location.read before) : heap.Related after := by
  refine {
    footprintCells := old.footprintCells
    footprint := old.footprint.mem_eq heap.geometry before after same
    cells := ?_
    roots := ?_
    unpagedPersistent := old.unpagedPersistent}
  · intro cell member
    exact cell.memory_transport heap.geometry.roots before after (old.cells cell member)
      (fun offset count positive fits => by rw [same])
      (by funext offset; exact congrFun same (cell.dataAddress offset.val))
  · intro root member
    have prior := old.roots root member
    unfold RootRelated at prior ⊢
    rw [words root member]
    exact prior


end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
