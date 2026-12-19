/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB.TraceBound
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Inv
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.ByteView

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- The `n / 8` bytes of `val` at `a` in the entry view. -/
def Reads {n : Nat} (a : BitVec 64) (val : BitVec n) : Prop :=
  CertiFFI.Card.ByteView.Reads e.V a val

/-- Segment B's entry conditions. -/
structure Ok : Prop where
  blkLo : e.blk.toNat + 40 ≤ 2 ^ 55
  rh : e.Reads (e.blk + 4#64) e.h
  rg : e.Reads e.gotA e.got
  rn : e.Reads e.got e.nv
  gLo : e.got.toNat + 8 ≤ 2 ^ 55
  /-- The block stores miss the code, the GOT slot and the global. -/
  code : ∀ i < codeLen, ¬ e.foot (e.pc0 + BitVec.ofNat 64 i)
  gotOut : ∀ i < 8, ¬ e.foot (e.gotA + BitVec.ofNat 64 i)
  nOut : ∀ i < 8, ¬ e.foot (e.got + BitVec.ofNat 64 i)
  hb : KitPie.Aligned e.b
  hl : KitPie.LowImage e.b hiGot

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB
