/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.MemoryFrameDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true

/-- Concrete local-free byte effects. -/
structure LocalFreeEffects (page base localNext : BitVec 64) (remaining : Nat)
    (before after : Mach) : Prop where
  head : readLE after.mem (page + 24#64) 8 = base
  link : readLE after.mem base 8 = localNext
  used : (readLE after.mem (page + 16#64) 4).toNat = remaining
  frame : MemoryFrame [⟨base, 8⟩, ⟨page + 16#64, 4⟩, ⟨page + 24#64, 8⟩] before after

namespace Heap

/-- Consume one cell and its owner root and return its block to the selected page's
local-free list (lean-runtime `freeLocalHead`). -/
def freeLocalHead (heap : Heap α) (page : Page) (restPages : List Page)
    (target : Cell α) (restCells : List (Cell α)) (tailRoots : List Root) : Heap α :=
  { heap with
    cells := restCells
    roots := tailRoots
    pages := {page with localFree := target.base :: page.localFree} :: restPages }

end Heap

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
