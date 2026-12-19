/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.HeapDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

namespace Heap

/-- Fresh raw storage has a logical identity and a storage right, not a source
value. The consumer commits its scalar constructor payload in a later step. -/
def allocatedCell (heap : Heap α) (page : Page) (base : BitVec 64) (spec : ScalarCtor α) : Cell α :=
  ⟨heap.nextObject, some page.id, base, spec, .raw⟩

def storageRoot (heap : Heap α) : Root :=
  ⟨heap.nextRoot, .register ⟨0, by decide⟩, .object heap.nextObject, .storage⟩

/-- First-page form avoids a hidden page-selection/reordering premise. The
selected page remains first, with its active head removed and one allocated
cell added. Physical capacity and local-free list do not change. -/
def allocateAtHead (heap : Heap α) (page : Page) (rest : List Page)
    (base : BitVec 64) (tail : List (BitVec 64)) (spec : ScalarCtor α) : Heap α :=
  { heap with
    cells := heap.allocatedCell page base spec :: heap.cells
    roots := heap.storageRoot :: heap.roots
    pages := { page with active := tail } :: rest
    nextObject := heap.nextObject + 1
    nextRoot := heap.nextRoot + 1 }

end Heap

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
