/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

/-- Suspend one EX value while its scalar bytes and logical size are updated.
The storage ticket is internal to the transition; no native byte is changed. -/
def Heap.beginUpdate (heap : Heap α) (target : Cell α) (rest : List (Cell α)) (size : Nat)
    (owner : Root) (tail : List Root) : Heap α :=
  {heap with
    cells := {target with phase := .raw, size := size} :: rest
    geometry := {heap.geometry with roots := {owner with mode := .storage} :: tail}}

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
