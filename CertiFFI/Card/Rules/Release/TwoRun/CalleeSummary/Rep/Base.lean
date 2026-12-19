/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.BaseDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.ByteMap
/-!
# `CalleeSummary.Rep.Base`: Mach, permissions, RC policy, header, layouts, free chain

Ported from lean-runtime (cfc6ef4c) `RC/Policy`, `Header`, `Heap`, `Alloc/FreeChain` (D2309):
`ArmState` becomes `Mach` (byte map + GPRs), `read_mem_bytes n a st` becomes `readLE st.mem a n`.
The LNSym `HeapSession`/`ObjectToken` spatial projections and the profile metadata are dropped.
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

namespace Header

theorem markLinear_preserves_fields (header : Header) :
    (markLinear header).rc = header.rc ∧
    (markLinear header).size = header.size ∧
    (markLinear header).tag = header.tag := by
  exact ⟨rfl, rfl, rfl⟩

end Header

namespace Alloc

theorem FreeChain.transport (before after : BitVec 64 → BitVec 64) (nodes : List (BitVec 64))
    (chain : FreeChain before nodes)
    (frame : ∀ node, node ∈ nodes → after node = before node) :
    FreeChain after nodes := by
  induction nodes with
  | nil => trivial
  | cons node tail ih =>
    refine ⟨?_, ih chain.2 ?_⟩
    · rw [frame node (by simp)]
      exact chain.1
    · intro address member
      exact frame address (by simp [member])

end Alloc

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
