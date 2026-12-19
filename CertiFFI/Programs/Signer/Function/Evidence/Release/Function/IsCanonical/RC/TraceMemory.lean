/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.RC.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.RC.TraceBound
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Inv
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.ByteView

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.RC
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
set_option autoImplicit false

namespace Ent
variable (e : Ent)

def stores (_ : Ent) : List (BitVec 64 × Nat) := []

def loads : List (BitVec 64 × Nat) := [(e.blk, 4)]

/-- The byte view at the start of trace step `k`: the entry view (no stores). -/
def viewAt (_ : Nat) : BitVec 64 → Option (BitVec 8) := e.V

/-- The `n / 8` bytes of `val` at `a` in the entry view. -/
def Reads {n : Nat} (a : BitVec 64) (val : BitVec n) : Prop :=
  CertiFFI.Card.ByteView.Reads e.V a val

structure Ok : Prop where
  blkLo : e.blk.toNat + 4 ≤ 2 ^ 55
  rc : e.Reads e.blk 1#32
  hb : KitPie.Aligned e.b
  hl : KitPie.LowImage e.b hiIsc

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.RC
