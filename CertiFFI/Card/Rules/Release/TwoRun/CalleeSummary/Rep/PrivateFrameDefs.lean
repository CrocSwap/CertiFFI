/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.HeapDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
namespace Heap

/-- Every changed interval is inside registered runtime-private storage and
outside represented allocator-page metadata. Stack/TLS callers discharge this
from their exact frame lease and the global region registration. -/
def PrivateWrites (heap : Heap α) (writes : List Region) : Prop :=
  ∀ write, write ∈ writes → ∃ region, region ∈ heap.privateRegions ∧
    region.region.Contains write ∧ ∀ page, page ∈ heap.pages → region.kind ≠ .allocator page.id

end Heap
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
