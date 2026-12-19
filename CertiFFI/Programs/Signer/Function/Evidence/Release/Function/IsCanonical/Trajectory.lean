/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Card.Rules.Release.Export.KitPie
/-!
# `Release.Function.IsCanonical.Trajectory`: the early exit's register trajectory (D2496 Ph1)

The entry data `Ent` of segment E (the entry GPRs, `SP_EL0`, the scalar's eight limb slots
`l0`, …, `l7` at `[X0 + 8, X0 + 72)`, the entry EL0 byte view and the load base) and, step by
step,
the GPRs `gAt`, `SP_EL0` `spAt` and the PC `pcAt` at the start of trace step `k`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export

/-- The early exit's entry data. -/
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
  /-- The load base (D2440): the code runs at `KitPie.atB b entry`. -/
  b : BitVec 64

namespace Ent
variable (e : Ent)

/-- The scalar object. -/
abbrev a : BitVec 64 := e.g0[0]

/-- `x15` after step 3, `x16` after steps 4, 5, `x17` after steps 7, 8 and 9, 10. -/
abbrev o01 : BitVec 64 := e.l0 ||| e.l1
abbrev o23 : BitVec 64 := e.l2 ||| e.l3
abbrev o03 : BitVec 64 := e.o01 ||| e.o23
abbrev o45 : BitVec 64 := e.l4 ||| e.l5
abbrev o46 : BitVec 64 := e.o45 ||| e.l6
abbrev o06 : BitVec 64 := e.o03 ||| e.o46
/-- The OR of all eight limb slots (`x16` after step 10, the `tst` operand). -/
abbrev oAll : BitVec 64 := e.o06 ||| e.l7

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
  | 13 => g.setIfInBounds 0 0#64
  | _ => g

/-- The GPRs at the start of trace step `k`. -/
def gAt : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt k)

/-- `SP_EL0` at the start of trace step `k` (the early exit has no frame). -/
def spAt (_ : Nat) : BitVec 64 := e.sp

/-- The run address of the entry at load base `b`. -/
abbrev pc0 : BitVec 64 := CertiFFI.Card.Rules.Release.Export.KitPie.atB e.b entry

/-- The PC at the start of trace step `k` (the return address after the `ret`). -/
def pcAt (k : Nat) : BitVec 64 :=
  if k < exitLen then e.pc0 + BitVec.ofNat 64 (4 * k) else e.g0[30]

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
