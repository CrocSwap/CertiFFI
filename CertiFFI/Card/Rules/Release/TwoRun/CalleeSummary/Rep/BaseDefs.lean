/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.ByteMapDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u
/-- The machine view a heap relation reads: a byte map and the general registers. -/
structure Mach where
  mem : ByteMap
  gpr : Vector (BitVec 64) 31

/-- Logical caller permissions (as lean-runtime's `Support.Permissions`). -/
structure Permissions where
  readable : BitVec 64 → Prop
  writable : BitVec 64 → Prop

/-- A nonwrapping half-open byte region. -/
def InRegion (base : BitVec 64) (size : Nat) (address : BitVec 64) : Prop :=
  base.toNat ≤ address.toNat ∧ address.toNat < base.toNat + size

namespace Header

/-- Pure Lean4.35 RC policy. This module has no ISA, native memory, register,
allocator-layout or machine-state dependency. Header bit widths are runtime
policy; their physical representation is established separately by Header. -/
def persistent (rc : BitVec 32) : Prop := rc = 0#32
def singleThreaded (rc : BitVec 32) : Prop := 0 < rc.toNat ∧ rc.toNat < 2^31
def sticky : BitVec 32 := 0x90000000#32
def stickyDrop : BitVec 32 := 0xa0000000#32
def incMax : Nat := 0x10000
def stuckST : BitVec 32 := 0x80010000#32
def unstuckMT (rc : BitVec 32) : Prop := sticky.toNat < rc.toNat
def neverFreed (rc : BitVec 32) : Prop := rc.toNat ≤ stickyDrop.toNat

end Header

/-- AArch64 little-endian Lean 4.35 header fields, before deletion-list reuse.
The size field is always used for small objects in this allocator. -/
structure Header where
  rc : BitVec 32
  size : BitVec 16
  other : BitVec 8
  tag : BitVec 8
  deriving DecidableEq, Repr

namespace Header

def read (base : BitVec 64) (state : Mach) : Header :=
  { rc := readLE state.mem base 4
    size := readLE state.mem (base + 4#64) 2
    other := readLE state.mem (base + 6#64) 1
    tag := readLE state.mem (base + 7#64) 1 }

def linearMask : BitVec 8 := 0x80#8

def markedLinear (header : Header) : Prop := header.other &&& linearMask ≠ 0#8

def markLinear (header : Header) : Header :=
  { header with other := header.other ||| linearMask }

/-- Element size accessor for scalar arrays; constructor field counts do not
use this mask. The object-tag precondition belongs to a typed consumer layout. -/
def scalarArrayElementSize (header : Header) : BitVec 8 := header.other &&& 0x7f#8

end Header

/-- Consumer-supplied object layout, including the eight-byte header. -/
structure Layout where
  bytes : Nat
  alignment : Nat
  headerFits : 8 ≤ bytes
  alignmentPositive : 0 < alignment
  deriving Repr

/-- Size class selection is supplied by a consumer. A future allocator producer
must establish that this class exists in its concrete heap configuration. -/
structure AllocRequest where
  layout : Layout
  usableBytes : Nat
  sizeClass : Nat
  fits : layout.bytes ≤ usableBytes
  headerSizeFits : layout.bytes < 2^16

structure LiveObject where
  base : BitVec 64
  request : AllocRequest

namespace LiveObject

def WellFormed (object : LiveObject) : Prop :=
  object.base ≠ 0#64 ∧
  object.base.toNat % object.request.layout.alignment = 0 ∧
  object.base.toNat + object.request.usableBytes ≤ 2^64

def Disjoint (first second : LiveObject) : Prop :=
  first.base.toNat + first.request.usableBytes ≤ second.base.toNat ∨
  second.base.toNat + second.request.usableBytes ≤ first.base.toNat

end LiveObject

namespace Alloc

/-- Raw-link chain used by the selected 4.35 pop. Extent ownership, nonzero
nodes, acyclicity and metadata separation are supplied by the pool invariant. -/
def FreeChain (readNext : BitVec 64 → BitVec 64) : List (BitVec 64) → Prop
  | [] => True
  | node :: tail => readNext node = tail.headD 0#64 ∧ FreeChain readNext tail

end Alloc

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
