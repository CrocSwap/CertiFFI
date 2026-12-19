/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.HeapDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

/-- Lean435 Linux lean_sarray_object: header8, size8, capacity8, then data. -/
def prefixBytes : Nat := 24
def alignedBytes (bytes : Nat) : Nat := 8 * ((bytes + 7) / 8)
def requestedBytes (elementSize capacity : Nat) : Nat := prefixBytes + elementSize * capacity
def alignedRequestBytes (elementSize capacity : Nat) : Nat := alignedBytes
    (requestedBytes elementSize capacity)

/-- Positive-size scalar elements, with no managed element ownership. Actual
Allocation requests 24+elementSize*capacity bytes, and the allocator's
usable extent may be larger. The sarray header does not store that extent. -/
structure Spec (α : Type u) where
  request : AllocRequest
  elementSize : Nat
  positive : 0 < elementSize
  elementBound : elementSize < 128
  capacity : Nat
  layout : request.layout.bytes = requestedBytes elementSize capacity
  payload : (size : Nat) → (Fin (size * elementSize) → BitVec 8) → α → Prop
  functional : ∀ size bytes first second, payload size bytes first → payload size bytes second
      → first = second

structure Cell (α : Type u) where
  id : ObjectId
  page : Option Nat
  base : BitVec 64
  spec : Spec α
  size : Nat
  linear : Bool
  phase : Rep.Phase α

namespace Cell
def object (cell : Cell α) : LiveObject := ⟨cell.base, cell.spec.request⟩
def dataAddress (cell : Cell α) (offset : Nat) : BitVec 64 := cell.base + BitVec.ofNat 64
    (prefixBytes + offset)
def dataBytes (cell : Cell α) (state : Mach) : Fin (cell.size * cell.spec.elementSize) → BitVec 8 :=
  fun offset => state.mem (cell.dataAddress offset.val)
def headerOther (cell : Cell α) : BitVec 8 := BitVec.ofNat 8 (cell.spec.elementSize
    + if cell.linear then 128 else 0)
def MetadataRelated (cell : Cell α) (state : Mach) : Prop :=
  cell.size ≤ cell.spec.capacity ∧
  match cell.phase with
  | .raw | .initializing => True
  | .live _ | .persistent _ | .disposing _ =>
      readLE state.mem (cell.base + 8#64) 8 = BitVec.ofNat 64 cell.size ∧
      readLE state.mem (cell.base + 16#64) 8 = BitVec.ofNat 64 cell.spec.capacity
def PayloadRelated (cell : Cell α) (state : Mach) : Prop :=
  match cell.phase with
  | .raw | .initializing => True
  | .live value | .persistent value | .disposing value => cell.spec.payload cell.size
      (cell.dataBytes state) value
def ModeAllowed (cell : Cell α) (mode : RootMode) : Prop :=
  match cell.phase with
  | .raw | .initializing => mode = .storage
  | .live _ | .persistent _ => mode = .owned ∨ mode = .borrowed
  | .disposing _ => mode = .disposal

/-- Complete ownership ledger for a heap containing scalar arrays only.
There are no managed element edges; mixed constructor/array incoming edges
need an explicit heterogeneous relation rather than a root-count shortcut. -/
def CountsRelated (cell : Cell α) (roots : List Root) (state : Mach) : Prop :=
  let rc := (Header.read cell.base state).rc
  match cell.phase with
  | .raw =>
      credits roots .storage cell.id = 1 ∧ credits roots .owned cell.id = 0 ∧
      credits roots .borrowed cell.id = 0 ∧ credits roots .disposal cell.id = 0
  | .initializing =>
      rc = 1#32 ∧ credits roots .storage cell.id = 1 ∧ credits roots .owned cell.id = 0 ∧
      credits roots .borrowed cell.id = 0 ∧ credits roots .disposal cell.id = 0
  | .live _ =>
      rc.toNat = credits roots .owned cell.id ∧ 0 < credits roots .owned cell.id ∧
      credits roots .owned cell.id < 2^31 ∧ credits roots .storage cell.id = 0
          ∧ credits roots .disposal cell.id = 0
  | .persistent _ => rc = 0#32 ∧ credits roots .storage cell.id = 0
      ∧ credits roots .disposal cell.id = 0
  | .disposing _ =>
      rc = 1#32 ∧ credits roots .disposal cell.id = 1 ∧ credits roots .owned cell.id = 0 ∧
      credits roots .borrowed cell.id = 0 ∧ credits roots .storage cell.id = 0

/-- The allocator returns uninitialized bytes. Object creation clears m_cs_sz,
initialized sarrays retain0 there and use size/capacity at+8/+16. -/
def HeaderRelated (cell : Cell α) (state : Mach) : Prop :=
  match cell.phase with
  | .raw => True
  | _ => (Header.read cell.base state).size = 0#16 ∧
      (Header.read cell.base state).other = cell.headerOther ∧ (Header.read cell.base state).tag
          = 248#8

structure Related (cell : Cell α) (roots : List Root) (state : Mach) : Prop where
  wellFormed : cell.object.WellFormed
  nonScalar : cell.base.getLsbD 0 = false
  header : cell.HeaderRelated state
  metadata : cell.MetadataRelated state
  payload : cell.PayloadRelated state
  counts : cell.CountsRelated roots state

def Exclusive (cell : Cell α) (roots : List Root) : Prop :=
  (∃ value, cell.phase = .live value) ∧ credits roots .owned cell.id = 1
      ∧ credits roots .borrowed cell.id = 0

end Cell

/-- Allocation geometry only. The dummy tag0 scalar spec is never asserted
to satisfy scalar Cell.Related; the actual sarray relation below has tag248. -/
def Cell.footprint (cell : Cell α) : Rep.Cell Unit where
  id := cell.id
  page := cell.page
  base := cell.base
  spec := {
    request := cell.spec.request
    tag := 0#8
    ctorTag := by decide
    payload := fun _ _ => True
    functional := fun _ _ _ _ _ => Subsingleton.elim _ _}
  phase := .raw

structure Heap (α : Type u) where
  cells : List (Cell α)
  geometry : Rep.Heap Unit

def RootRelated (cells : List (Cell α)) (root : Root) (state : Mach) : Prop :=
  match root.value with
  | .scalar value => root.location.read state = Scalar.encode value ∧ (root.mode = .owned
      ∨ root.mode = .borrowed)
  | .object id => ∃ cell, cell ∈ cells ∧ cell.id = id ∧ root.location.read state = cell.base
      ∧ cell.ModeAllowed root.mode

namespace Heap

/-- Complete sequential scalar-array heap, with every root, allocator page,
private region and RC accounted for. This initial typed relation admits only
sarray cells, so no constructor incoming edges are silently omitted. -/
structure Related (heap : Heap α) (state : Mach) : Prop where
  footprintCells : heap.geometry.cells = heap.cells.map Cell.footprint
  footprint : heap.geometry.FootprintRelated state
  cells : ∀ cell, cell ∈ heap.cells → cell.Related heap.geometry.roots state
  roots : ∀ root, root ∈ heap.geometry.roots → RootRelated heap.cells root state
  unpagedPersistent : ∀ cell, cell ∈ heap.cells → cell.page = none → ∃ value, cell.phase
      = .persistent value

end Heap

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
