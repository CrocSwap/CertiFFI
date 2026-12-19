/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.InvRegs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- A view with the `n` bytes `f 0, …, f (n-1)` written at `va`. -/
def wr (W : BitVec 64 → Option (BitVec 8)) (va : BitVec 64) (n : Nat) (f : Nat → BitVec 8) :
    BitVec 64 → Option (BitVec 8) :=
  fun x => if (x - va).toNat < n then some (f (x - va).toNat) else W x

/-- Byte `j` of a little-endian value. -/
abbrev le {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

/-- The memory write of trace step `k`. -/
def stepV (k : Nat) (W : BitVec 64 → Option (BitVec 8)) : BitVec 64 → Option (BitVec 8) :=
  match k with
  | 0 => wr W (e.sp - 32#64) 16 (le (e.g0[30] ++ e.g0[29]))
  | 1 => wr W (e.sp - 16#64) 8 (le e.g0[19])
  | 14 => wr W (e.a + e.n + 24#64) 1 (le e.g0[1])
  | 15 => wr W (e.a + 8#64) 8 (le (e.n + 1#64))
  | _ => W

/-- The EL0 byte view at the start of trace step `k`. -/
def viewAt : Nat → BitVec 64 → Option (BitVec 8)
  | 0 => e.V
  | k + 1 => e.stepV k (viewAt k)

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
