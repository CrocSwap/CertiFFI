/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

/-- Concrete byte-array meaning, with the linearity bit independent of the
one-byte element size. This predicate imposes no managed element references. -/
def Spec.IsByteArray (spec : Spec (List (BitVec 8))) : Prop :=
  spec.elementSize = 1 ∧ ∀ size bytes value, spec.payload size bytes value ↔ value = List.ofFn bytes

def byteArraySpec (request : AllocRequest) (capacity : Nat)
    (layout : request.layout.bytes = requestedBytes 1 capacity) : Spec (List (BitVec 8)) where
  request := request
  elementSize := 1
  positive := by decide
  elementBound := by decide
  capacity := capacity
  layout := layout
  payload := fun _ bytes value => value = List.ofFn bytes
  functional := fun _ _ _ _ first second => first.trans second.symm

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
