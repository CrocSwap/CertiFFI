/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Card.Rules.Release.Export.KitPie

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail
open CertiFFI.Card.Rules.Release.Export

/-- Word 42 jumps over the decrement and cold paths, landing on word 46. -/
def idx (k : Nat) : Nat := if k = 0 then 42 else 45 + k
abbrev lenT : Nat := 8

structure Ent where
  g0 : Vector (BitVec 64) 31
  saved : Vector (BitVec 64) 31
  sp : BitVec 64
  V : BitVec 64 → Option (BitVec 8)
  b : BitVec 64

namespace Ent
variable (e : Ent)

abbrev z : BitVec 1 := BitVec.ofBool (e.g0[20] - 1#64 == 0#64)
abbrev result : BitVec 64 := if e.g0[20] = 1#64 then 1#64 else 0#64

def stepG (k : Nat) (g : Vector (BitVec 64) 31) : Vector (BitVec 64) 31 :=
  match k with
  | 2 => g.setIfInBounds 0 e.result
  | 3 => (g.setIfInBounds 20 e.saved[20]).setIfInBounds 19 e.saved[19]
  | 4 => g.setIfInBounds 23 e.saved[23]
  | 5 => (g.setIfInBounds 22 e.saved[22]).setIfInBounds 21 e.saved[21]
  | 6 => (g.setIfInBounds 29 e.saved[29]).setIfInBounds 30 e.saved[30]
  | _ => g

def gAt : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt k)

def spAt (k : Nat) := if k < 7 then e.sp else e.sp + 64#64

abbrev pc0 : BitVec 64 := CertiFFI.Card.Rules.Release.Export.KitPie.atB e.b entry
def pcAt (k : Nat) := if k < lenT then e.pc0 + BitVec.ofNat 64 (4 * idx k) else e.saved[30]

end Ent
end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail
