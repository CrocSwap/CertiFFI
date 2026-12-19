/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit false

universe u
variable {α : Type u}

/-- **The ST-heap invariant** (scalar heap). -/
def Heap.STHeap (heap : Heap α) (M : Mach) : Prop := heap.Related M

namespace SArray

/-- **The ST-heap invariant** (scalar-array heap). -/
def Heap.STHeap (heap : Heap α) (M : Mach) : Prop := heap.Related M

end SArray
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
