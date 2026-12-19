/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main.TraceBound
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Inv
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.ByteView

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- Segment A's load sources (steps 0, 1, 2, 6), as (VA, bytes). -/
def loads : List (BitVec 64 × Nat) :=
  [(e.a + 8#64, 16), (e.a + 24#64, 16), (e.a + 40#64, 16), (e.a + 56#64, 16)]

/-- The `n / 8` bytes of `val` at `a` in the entry view. -/
def Reads {n : Nat} (a : BitVec 64) (val : BitVec n) : Prop :=
  CertiFFI.Card.ByteView.Reads e.V a val

/-- Segment A's entry conditions. -/
structure Ok : Prop where
  aLo : e.a.toNat + 72 ≤ 2 ^ 55
  r0 : e.Reads (e.a + 8#64) e.l0
  r1 : e.Reads (e.a + 16#64) e.l1
  r2 : e.Reads (e.a + 24#64) e.l2
  r3 : e.Reads (e.a + 32#64) e.l3
  r4 : e.Reads (e.a + 40#64) e.l4
  r5 : e.Reads (e.a + 48#64) e.l5
  r6 : e.Reads (e.a + 56#64) e.l6
  r7 : e.Reads (e.a + 64#64) e.l7
  /-- The guard passes: no limb slot has a high-32 bit set. -/
  lo : e.oAll &&& 0xffffffff00000000#64 = 0#64
  spAl : e.sp.toNat % 16 = 0
  spLo : 64 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  /-- The frame misses the code. -/
  code : ∀ i < codeLen, ¬ e.foot (e.pc0 + BitVec.ofNat 64 i)
  hb : KitPie.Aligned e.b
  hl : KitPie.LowImage e.b hiIsc

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
