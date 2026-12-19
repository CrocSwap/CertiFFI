/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail.TraceBound
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Inv
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.ByteView

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
set_option autoImplicit false

namespace Ent
variable (e : Ent)

def stores (_ : Ent) : List (BitVec 64 × Nat) := []

def loads : List (BitVec 64 × Nat) := [(e.sp, 64)]

/-- The byte view at the start of trace step `k`: the entry view (no stores). -/
def viewAt (_ : Nat) : BitVec 64 → Option (BitVec 8) := e.V

/-- The `n / 8` bytes of `val` at `a` in the entry view. -/
def Reads {n : Nat} (a : BitVec 64) (val : BitVec n) : Prop :=
  CertiFFI.Card.ByteView.Reads e.V a val

structure Ok : Prop where
  spLo : e.sp.toNat + 64 ≤ 2 ^ 55
  al : e.sp.toNat % 16 = 0
  lr : e.saved[30].toNat < 2 ^ 55
  r29 : e.Reads e.sp e.saved[29]
  r30 : e.Reads (e.sp + 8#64) e.saved[30]
  r23 : e.Reads (e.sp + 16#64) e.saved[23]
  r22 : e.Reads (e.sp + 32#64) e.saved[22]
  r21 : e.Reads (e.sp + 40#64) e.saved[21]
  r20 : e.Reads (e.sp + 48#64) e.saved[20]
  r19 : e.Reads (e.sp + 56#64) e.saved[19]
  hb : KitPie.Aligned e.b
  hl : KitPie.LowImage e.b hiIsc

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail
