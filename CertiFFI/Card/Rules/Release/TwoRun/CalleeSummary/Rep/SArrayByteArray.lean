/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayByteArrayDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
/-!
# `CalleeSummary.Rep.SArrayByteArray`

Ported from lean-runtime cfc6ef4c `Representation/SArray/ByteArray.lean` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

theorem byteArraySpec_isByteArray (request : AllocRequest) (capacity : Nat)
    (layout : request.layout.bytes = requestedBytes 1 capacity) :
        (byteArraySpec request capacity layout).IsByteArray :=
  ⟨rfl, fun _ _ _ => Iff.rfl⟩

theorem byte_array_length (heap : Heap (List (BitVec 8))) (state : Mach)
    (related : heap.Related state)
    (cell : Cell (List (BitVec 8))) (member : cell ∈ heap.cells) (byteArray : cell.spec.IsByteArray)
    (value : List (BitVec 8)) (phase : cell.phase = .live value) : value.length = cell.size := by
  have payload := (related.cells cell member).payload
  simp only [Cell.PayloadRelated, phase] at payload
  have contents := (byteArray.2 cell.size (cell.dataBytes state) value).mp payload
  rw [contents, List.length_ofFn, byteArray.1, Nat.mul_one]

theorem byte_array_read (heap : Heap (List (BitVec 8))) (state : Mach)
    (related : heap.Related state)
    (cell : Cell (List (BitVec 8))) (member : cell ∈ heap.cells) (byteArray : cell.spec.IsByteArray)
    (value : List (BitVec 8)) (phase : cell.phase = .live value) (index : Nat)
        (bound : index < cell.size) :
    value[index]'(by
        rw [byte_array_length heap state related cell member byteArray value phase]
        exact bound) =
      state.mem (cell.dataAddress index) := by
  have payload := (related.cells cell member).payload
  simp only [Cell.PayloadRelated, phase] at payload
  have contents := (byteArray.2 cell.size (cell.dataBytes state) value).mp payload
  simp only [contents, List.getElem_ofFn, Cell.dataBytes]

theorem byte_array_other (cell : Cell (List (BitVec 8))) (byteArray : cell.spec.IsByteArray) :
    cell.headerOther &&& 127#8 = 1#8 := by
  unfold Cell.headerOther
  rw [byteArray.1]
  cases cell.linear <;> rfl

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
