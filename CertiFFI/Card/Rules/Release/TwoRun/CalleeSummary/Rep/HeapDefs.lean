/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.ObjectDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

structure Region where
  base : BitVec 64
  bytes : Nat

namespace Region

def WellFormed (region : Region) : Prop := region.base.toNat + region.bytes ≤ 2^64

def Disjoint (first second : Region) : Prop :=
  first.base.toNat + first.bytes ≤ second.base.toNat ∨
  second.base.toNat + second.bytes ≤ first.base.toNat

def Contains (outer inner : Region) : Prop :=
  outer.base.toNat ≤ inner.base.toNat ∧
  inner.base.toNat + inner.bytes ≤ outer.base.toNat + outer.bytes

end Region

inductive PrivateKind where
  | stack | allocator (page : Nat) | tls | other
  deriving DecidableEq, BEq, Repr

structure PrivateRegion where
  id : Nat
  kind : PrivateKind
  region : Region

/-- Current 4.35 small-page view. All physical blocks are partitioned into
active-free, local-free and allocated cells; used counts allocated cells in
all phases. Requested object layouts may differ within the same allocator class. -/
structure Page where
  id : Nat
  base : BitVec 64
  metadataBytes : Nat
  usableBytes : Nat
  alignment : Nat
  sizeClass : Nat
  blocks : List (BitVec 64)
  active : List (BitVec 64)
  localFree : List (BitVec 64)

namespace Page

def metadata (page : Page) : Region := ⟨page.base, page.metadataBytes⟩
def block (page : Page) (base : BitVec 64) : Region := ⟨base, page.usableBytes⟩

def allocated (page : Page) (cells : List (Cell α)) : List (Cell α) :=
  cells.filter (fun cell => cell.page == some page.id)

def allocatedBases (page : Page) (cells : List (Cell α)) : List (BitVec 64) :=
  (page.allocated cells).map Cell.base

/-- Byte-level allocator representation, not a desired allocation/free reply. -/
structure Related (page : Page) (cells : List (Cell α)) (permissions : Permissions)
    (state : Mach) : Prop where
  metadataFits : 32 ≤ page.metadataBytes
  metadataBounds : page.metadata.WellFormed
  usableHeader : 8 ≤ page.usableBytes
  alignmentPositive : 0 < page.alignment
  capacityBound : page.blocks.length < 2^16
  uniqueBlocks : page.blocks.Nodup
  partition : List.Perm (page.active ++ page.localFree ++ page.allocatedBases cells) page.blocks
  activeHead : readLE state.mem (page.base + 8#64) 8 = page.active.headD 0#64
  localHead : readLE state.mem (page.base + 24#64) 8 = page.localFree.headD 0#64
  used : (readLE state.mem (page.base + 16#64) 4).toNat = (page.allocated cells).length
  capacity : (readLE state.mem (page.base + 20#64) 2).toNat = page.blocks.length
  activeChain : Alloc.FreeChain (fun node => readLE state.mem node 8) page.active
  localChain : Alloc.FreeChain (fun node => readLE state.mem node 8) page.localFree
  geometry : ∀ base, base ∈ page.blocks →
    base ≠ 0#64 ∧ base.getLsbD 0 = false ∧ base.toNat % page.alignment = 0 ∧
    (page.block base).WellFormed
  blocksApart : ∀ first, first ∈ page.blocks → ∀ second, second ∈ page.blocks →
    first ≠ second → (page.block first).Disjoint (page.block second)
  allocatedClass : ∀ cell, cell ∈ cells → cell.page = some page.id →
    cell.spec.request.usableBytes = page.usableBytes ∧
    cell.spec.request.sizeClass = page.sizeClass ∧
    cell.spec.request.layout.alignment ∣ page.alignment
  metadataReadable : ∀ offset, offset < page.metadataBytes →
    permissions.readable (page.base + BitVec.ofNat 64 offset)
  metadataWritable : ∀ offset, offset < page.metadataBytes →
    permissions.writable (page.base + BitVec.ofNat 64 offset)
  blockReadable : ∀ base, base ∈ page.blocks → ∀ offset, offset < page.usableBytes →
    permissions.readable (base + BitVec.ofNat 64 offset)
  blockWritable : ∀ base, base ∈ page.blocks → ∀ offset, offset < page.usableBytes →
    permissions.writable (base + BitVec.ofNat 64 offset)

end Page

/-! Global simulation relation for the pilot's sequential scalar-constructor
heap footprint. It accounts for every block of each represented page, every
represented object/root, and disjoint runtime-private areas. This is a relation
to be preserved by executable producers, not an initial-heap producer or a
claim that arbitrary Lean object kinds/OS mappings have been established. -/

structure Heap (α : Type u) where
  permissions : Permissions
  cells : List (Cell α)
  roots : List Root
  pages : List Page
  privateRegions : List PrivateRegion
  nextObject : Nat
  nextRoot : Nat
  nextPage : Nat
  nextPrivate : Nat

namespace Heap

def PrivateByte (heap : Heap α) (address : BitVec 64) : Prop :=
  ∃ region, region ∈ heap.privateRegions ∧
    InRegion region.region.base region.region.bytes address

def cellRegion (cell : Cell α) : Region := ⟨cell.base, cell.spec.request.usableBytes⟩

/-- Concrete/logical global heap representation. The first version has scalar
constructors only (no managed child edges); RC credits are external physical
roots. Raw storage, persistent values and disposal rights remain distinguished. -/
structure Related (heap : Heap α) (state : Mach) : Prop where
  cells : ∀ cell, cell ∈ heap.cells → cell.Related heap.roots state
  roots : ∀ root, root ∈ heap.roots → RootRelated heap.cells root state
  pages : ∀ page, page ∈ heap.pages → page.Related heap.cells heap.permissions state
  objectIds : (heap.cells.map Cell.id).Nodup
  objectBases : (heap.cells.map Cell.base).Nodup
  rootIds : (heap.roots.map Root.id).Nodup
  rootLocations : (heap.roots.map Root.location).Nodup
  pageIds : (heap.pages.map Page.id).Nodup
  privateIds : (heap.privateRegions.map PrivateRegion.id).Nodup
  objectFresh : ∀ cell, cell ∈ heap.cells → cell.id < heap.nextObject
  rootFresh : ∀ root, root ∈ heap.roots → root.id < heap.nextRoot
  pageFresh : ∀ page, page ∈ heap.pages → page.id < heap.nextPage
  privateFresh : ∀ region, region ∈ heap.privateRegions → region.id < heap.nextPrivate
  rootAdmitted : ∀ root, root ∈ heap.roots → root.location.Admitted heap.permissions
  rootSlot : ∀ root, root ∈ heap.roots → ∀ address, root.location = .slot address →
    ∃ region, region ∈ heap.privateRegions ∧ region.kind = .stack ∧
      region.region.Contains ⟨address, 8⟩
  rootSlotsApart : ∀ first, first ∈ heap.roots → ∀ second, second ∈ heap.roots →
    first.id ≠ second.id → ∀ a b, first.location = .slot a → second.location = .slot b →
    (Region.mk a 8).Disjoint ⟨b, 8⟩
  cellPages : ∀ cell, cell ∈ heap.cells → ∀ id, cell.page = some id →
    ∃ page, page ∈ heap.pages ∧ page.id = id
  unpagedPersistent : ∀ cell, cell ∈ heap.cells → cell.page = none →
    ∃ value, cell.phase = .persistent value
  pageMetadata : ∀ page, page ∈ heap.pages →
    ∃ region, region ∈ heap.privateRegions ∧ region.kind = .allocator page.id ∧
      region.region = page.metadata
  privateBounds : ∀ region, region ∈ heap.privateRegions → region.region.WellFormed
  privateApart : ∀ first, first ∈ heap.privateRegions → ∀ second, second ∈ heap.privateRegions →
    first.id ≠ second.id → first.region.Disjoint second.region
  cellsApart : ∀ first, first ∈ heap.cells → ∀ second, second ∈ heap.cells →
    first.base ≠ second.base → first.object.Disjoint second.object
  cellsPrivate : ∀ cell, cell ∈ heap.cells → ∀ region, region ∈ heap.privateRegions →
    (cellRegion cell).Disjoint region.region
  blocksPrivate : ∀ page, page ∈ heap.pages → ∀ base, base ∈ page.blocks →
    ∀ region, region ∈ heap.privateRegions → (page.block base).Disjoint region.region
  pagesApart : ∀ first, first ∈ heap.pages → ∀ second, second ∈ heap.pages →
    first.id ≠ second.id → ∀ a, a ∈ first.blocks → ∀ b, b ∈ second.blocks →
    (first.block a).Disjoint (second.block b)
  freeCells : ∀ page, page ∈ heap.pages → ∀ base, base ∈ page.active ++ page.localFree →
    ∀ cell, cell ∈ heap.cells → (page.block base).Disjoint (cellRegion cell)
  cellReadable : ∀ cell, cell ∈ heap.cells → ∀ offset, offset < cell.spec.request.usableBytes →
    heap.permissions.readable (cell.base + BitVec.ofNat 64 offset)
  cellWritable : ∀ cell, cell ∈ heap.cells → ∀ offset, offset < cell.spec.request.usableBytes →
    heap.permissions.writable (cell.base + BitVec.ofNat 64 offset)
  privateReadable : ∀ region, region ∈ heap.privateRegions → ∀ offset,
      offset < region.region.bytes →
    heap.permissions.readable (region.region.base + BitVec.ofNat 64 offset)
  privateWritable : ∀ region, region ∈ heap.privateRegions → ∀ offset,
      offset < region.region.bytes →
    heap.permissions.writable (region.region.base + BitVec.ofNat 64 offset)

end Heap

namespace Heap

/-- Global allocator, extent, root-location and private-region geometry, without
asserting scalar header or payload bytes. The cell specs in this view supply
only allocation requests; boxed constructors use this same footprint layer. -/
structure FootprintRelated (heap : Heap α) (state : Mach) : Prop where
  wellFormed : ∀ cell, cell ∈ heap.cells → cell.object.WellFormed
  pages : ∀ page, page ∈ heap.pages → page.Related heap.cells heap.permissions state
  objectIds : (heap.cells.map Cell.id).Nodup
  objectBases : (heap.cells.map Cell.base).Nodup
  rootIds : (heap.roots.map Root.id).Nodup
  rootLocations : (heap.roots.map Root.location).Nodup
  pageIds : (heap.pages.map Page.id).Nodup
  privateIds : (heap.privateRegions.map PrivateRegion.id).Nodup
  objectFresh : ∀ cell, cell ∈ heap.cells → cell.id < heap.nextObject
  rootFresh : ∀ root, root ∈ heap.roots → root.id < heap.nextRoot
  pageFresh : ∀ page, page ∈ heap.pages → page.id < heap.nextPage
  privateFresh : ∀ region, region ∈ heap.privateRegions → region.id < heap.nextPrivate
  rootAdmitted : ∀ root, root ∈ heap.roots → root.location.Admitted heap.permissions
  rootSlot : ∀ root, root ∈ heap.roots → ∀ address, root.location = .slot address →
    ∃ region, region ∈ heap.privateRegions ∧ region.kind = .stack ∧
      region.region.Contains ⟨address, 8⟩
  rootSlotsApart : ∀ first, first ∈ heap.roots → ∀ second, second ∈ heap.roots →
    first.id ≠ second.id → ∀ a b, first.location = .slot a → second.location = .slot b →
    (Region.mk a 8).Disjoint ⟨b, 8⟩
  cellPages : ∀ cell, cell ∈ heap.cells → ∀ id, cell.page = some id →
    ∃ page, page ∈ heap.pages ∧ page.id = id
  pageMetadata : ∀ page, page ∈ heap.pages →
    ∃ region, region ∈ heap.privateRegions ∧ region.kind = .allocator page.id ∧
      region.region = page.metadata
  privateBounds : ∀ region, region ∈ heap.privateRegions → region.region.WellFormed
  privateApart : ∀ first, first ∈ heap.privateRegions → ∀ second, second ∈ heap.privateRegions →
    first.id ≠ second.id → first.region.Disjoint second.region
  cellsApart : ∀ first, first ∈ heap.cells → ∀ second, second ∈ heap.cells →
    first.base ≠ second.base → first.object.Disjoint second.object
  cellsPrivate : ∀ cell, cell ∈ heap.cells → ∀ region, region ∈ heap.privateRegions →
    (cellRegion cell).Disjoint region.region
  blocksPrivate : ∀ page, page ∈ heap.pages → ∀ base, base ∈ page.blocks →
    ∀ region, region ∈ heap.privateRegions → (page.block base).Disjoint region.region
  pagesApart : ∀ first, first ∈ heap.pages → ∀ second, second ∈ heap.pages →
    first.id ≠ second.id → ∀ a, a ∈ first.blocks → ∀ b, b ∈ second.blocks →
    (first.block a).Disjoint (second.block b)
  freeCells : ∀ page, page ∈ heap.pages → ∀ base, base ∈ page.active ++ page.localFree →
    ∀ cell, cell ∈ heap.cells → (page.block base).Disjoint (cellRegion cell)
  cellReadable : ∀ cell, cell ∈ heap.cells → ∀ offset, offset < cell.spec.request.usableBytes →
    heap.permissions.readable (cell.base + BitVec.ofNat 64 offset)
  cellWritable : ∀ cell, cell ∈ heap.cells → ∀ offset, offset < cell.spec.request.usableBytes →
    heap.permissions.writable (cell.base + BitVec.ofNat 64 offset)
  privateReadable : ∀ region, region ∈ heap.privateRegions → ∀ offset,
      offset < region.region.bytes →
    heap.permissions.readable (region.region.base + BitVec.ofNat 64 offset)
  privateWritable : ∀ region, region ∈ heap.privateRegions → ∀ offset,
      offset < region.region.bytes →
    heap.permissions.writable (region.region.base + BitVec.ofNat 64 offset)

end Heap

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
