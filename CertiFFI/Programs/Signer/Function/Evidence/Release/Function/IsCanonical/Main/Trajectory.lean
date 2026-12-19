/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Card.Rules.Release.Export.KitPie
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Inv
/-!
# `Release.Function.IsCanonical.Main.Trajectory`: segment A's trajectory (D2496 Ph1 I2)

Segment A is `isCanonical`'s path to its allocator call: the guard (words 0-12, `b.eq` taken),
then the frame and the packing (words 15-24), up to the `bl` (word 25). Trace step `k` runs word
`idx k` (`k` up to 12, `k + 2` after). `Ent` is the entry data (as segment E's); `gAt`, `spAt`,
`pcAt` and `viewAt` the GPRs, `SP_EL0`, PC and byte view at the start of step `k`. The frame's
four stores (`stores`) are below the entry `SP`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (le wr)
set_option autoImplicit false

/-- Segment A's length: trace steps 0-22 and the `bl` site (23). -/
abbrev lenA : Nat := 24

/-- The word index of trace step `k` (the `b.eq` skips words 13, 14). -/
def idx (k : Nat) : Nat := if k ≤ 12 then k else k + 2

/-- Segment A's entry data. -/
structure Ent where
  /-- The entry GPRs (`X0` the scalar object, `X30` the caller's return address). -/
  g0 : Vector (BitVec 64) 31
  /-- The entry `SP_EL0`. -/
  sp : BitVec 64
  /-- The scalar's limb slots `[X0 + 8 + 8 j]`. -/
  l0 : BitVec 64
  l1 : BitVec 64
  l2 : BitVec 64
  l3 : BitVec 64
  l4 : BitVec 64
  l5 : BitVec 64
  l6 : BitVec 64
  l7 : BitVec 64
  /-- The entry EL0 byte view. -/
  V : BitVec 64 → Option (BitVec 8)
  /-- The load base (D2440). -/
  b : BitVec 64

namespace Ent
variable (e : Ent)

abbrev a : BitVec 64 := e.g0[0]
abbrev o01 : BitVec 64 := e.l0 ||| e.l1
abbrev o23 : BitVec 64 := e.l2 ||| e.l3
abbrev o03 : BitVec 64 := e.o01 ||| e.o23
abbrev o45 : BitVec 64 := e.l4 ||| e.l5
abbrev o46 : BitVec 64 := e.o45 ||| e.l6
abbrev o06 : BitVec 64 := e.o03 ||| e.o46
abbrev oAll : BitVec 64 := e.o06 ||| e.l7
/-- The packed limbs (`x20`, …, `x23` after steps 19-22): `lo ||| hi <<< 32`. -/
abbrev p0 : BitVec 64 := e.l0 ||| e.l1 <<< 32
abbrev p1 : BitVec 64 := e.l2 ||| e.l3 <<< 32
abbrev p2 : BitVec 64 := e.l4 ||| e.l5 <<< 32
abbrev p3 : BitVec 64 := e.l6 ||| e.l7 <<< 32

/-- The GPR write of trace step `k`. -/
def stepG (k : Nat) (g : Vector (BitVec 64) 31) : Vector (BitVec 64) 31 :=
  match k with
  | 0 => (g.setIfInBounds 8 e.l0).setIfInBounds 9 e.l1
  | 1 => (g.setIfInBounds 10 e.l2).setIfInBounds 11 e.l3
  | 2 => (g.setIfInBounds 12 e.l4).setIfInBounds 13 e.l5
  | 3 => g.setIfInBounds 15 e.o01
  | 4 => g.setIfInBounds 16 e.o23
  | 5 => g.setIfInBounds 16 e.o03
  | 6 => (g.setIfInBounds 14 e.l6).setIfInBounds 15 e.l7
  | 7 => g.setIfInBounds 17 e.o45
  | 8 => g.setIfInBounds 17 e.o46
  | 9 => g.setIfInBounds 16 e.o06
  | 10 => g.setIfInBounds 16 e.oAll
  | 17 => g.setIfInBounds 29 (e.sp - 64#64)
  | 18 => g.setIfInBounds 0 40#64
  | 19 => g.setIfInBounds 20 e.p0
  | 20 => g.setIfInBounds 21 e.p1
  | 21 => g.setIfInBounds 22 e.p2
  | 22 => g.setIfInBounds 23 e.p3
  | _ => g

/-- The GPRs at the start of trace step `k`. -/
def gAt : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt k)

/-- `SP_EL0` at the start of trace step `k`: the frame is pushed at step 13. -/
def spAt (k : Nat) : BitVec 64 := if k ≤ 13 then e.sp else e.sp - 64#64

/-- The run address of the entry at load base `b`. -/
abbrev pc0 : BitVec 64 := CertiFFI.Card.Rules.Release.Export.KitPie.atB e.b entry

/-- The PC at the start of trace step `k`. -/
def pcAt (k : Nat) : BitVec 64 := e.pc0 + BitVec.ofNat 64 (4 * idx k)

/-- The frame's stores: `x29, x30` at `SP - 64`, `x23` at `SP - 48`, `x22, x21` at `SP - 32`,
`x20, x19` at `SP - 16`. -/
def stores : List (BitVec 64 × Nat) :=
  [(e.sp - 64#64, 16), (e.sp - 48#64, 8), (e.sp - 32#64, 16), (e.sp - 16#64, 16)]

/-- The bytes segment A may write. -/
def foot (x : BitVec 64) : Prop := ∃ r ∈ e.stores, InFootX r.1 r.2 x

/-- The byte-view write of trace step `k`. -/
def stepV (k : Nat) (W : BitVec 64 → Option (BitVec 8)) : BitVec 64 → Option (BitVec 8) :=
  match k with
  | 13 => wr W (e.sp - 64#64) 16 (le (e.g0[30] ++ e.g0[29]))
  | 14 => wr W (e.sp - 48#64) 8 (le e.g0[23])
  | 15 => wr W (e.sp - 32#64) 16 (le (e.g0[21] ++ e.g0[22]))
  | 16 => wr W (e.sp - 16#64) 16 (le (e.g0[19] ++ e.g0[20]))
  | _ => W

/-- The byte view at the start of trace step `k`. -/
def viewAt : Nat → BitVec 64 → Option (BitVec 8)
  | 0 => e.V
  | k + 1 => e.stepV k (viewAt k)

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
