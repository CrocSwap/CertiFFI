/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

def Heap.commitRaw (heap : Heap α) (target : Cell α) (rest : List (Cell α)) (value : α)
    (owner : Root) (tail : List Root) : Heap α :=
  {heap with
    cells := {target with phase := .live value} :: rest
    geometry := {heap.geometry with roots := {owner with mode := .owned} :: tail}}

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
