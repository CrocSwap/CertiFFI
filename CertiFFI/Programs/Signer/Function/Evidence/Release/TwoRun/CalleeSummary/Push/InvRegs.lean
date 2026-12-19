/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.InvEntry
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.CodeWords
public import CertiFFI.Card.Rules.Release.Export.KitPie

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- The object. -/
abbrev a : BitVec 64 := e.g0[0]

/-- The entry PC at the load base. -/
abbrev pc0 : BitVec 64 := KitPie.atB e.b entry

/-- The GPR write of trace step `k`. -/
def stepG (k : Nat) (g : Vector (BitVec 64) 31) : Vector (BitVec 64) 31 :=
  match k with
  | 2 => g.setIfInBounds 29 (e.sp - 32#64)
  | 3 => (g.setIfInBounds 8 e.n).setIfInBounds 9 e.c
  | 4 => g.setIfInBounds 19 ((e.g0[1].setWidth 32).setWidth 64)
  | 5 => g.setIfInBounds 8 (e.n + 1#64)
  | 8 => g.setIfInBounds 8 (e.rc.setWidth 64)
  | 11 => g.setIfInBounds 8 e.n
  | 12 => g.setIfInBounds 9 (e.a + e.n)
  | 13 => g.setIfInBounds 8 (e.n + 1#64)
  | 16 => g.setIfInBounds 19 e.g0[19]
  | 17 => (g.setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30]
  | _ => g

/-- The GPRs at the start of trace step `k`. -/
def gAt : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt k)

/-- `SP_EL0` at the start of trace step `k`. -/
def spAt (k : Nat) : BitVec 64 := if 1 ≤ k ∧ k ≤ 17 then e.sp - 32#64 else e.sp

/-- The PC at the start of trace step `k` (the return address after the `ret`). -/
def pcAt (k : Nat) : BitVec 64 :=
  if k < fastLen then e.pc0 + BitVec.ofNat 64 (4 * idx k) else e.g0[30]

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
