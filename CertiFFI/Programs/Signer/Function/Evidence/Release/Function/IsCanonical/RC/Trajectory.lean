/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Card.Rules.Release.Export.KitPie

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.RC
open CertiFFI.Card.Rules.Release.Export

/-- The RC path's entry data. -/
structure Ent where
  g0 : Vector (BitVec 64) 31
  sp : BitVec 64
  V : BitVec 64 → Option (BitVec 8)
  b : BitVec 64

namespace Ent
variable (e : Ent)

abbrev blk : BitVec 64 := e.g0[19]

def stepG (k : Nat) (g : Vector (BitVec 64) 31) : Vector (BitVec 64) 31 :=
  match k with
  | 0 => g.setIfInBounds 8 1#64
  | 1 => g.setIfInBounds 20 e.g0[0]
  | 2 => g.setIfInBounds 9 0#64
  | 4 => g.setIfInBounds 0 e.blk
  | _ => g

def gAt : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt k)

/-- `SP_EL0` at the start of trace step `k` (SP is unchanged). -/
def spAt (_ : Nat) : BitVec 64 := e.sp

/-- The run address of the entry at load base `b`. -/
abbrev pc0 : BitVec 64 := CertiFFI.Card.Rules.Release.Export.KitPie.atB e.b entry

/-- The PC at the start of trace step `k`. -/
def pcAt (k : Nat) := e.pc0 + BitVec.ofNat 64 (4 * (36 + k))

end Ent
end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.RC
