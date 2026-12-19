/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Site
/-!
# `Release.Function.IsCanonical.Main.Site`: the early exit's per-step site facts (D2496 Ph1)

`words k` is `word k` (segment E runs words 0 to 14 in order). `Site k u`: the LDP site at the four
limb-pair loads (its values read from `u`'s EL0 view), the `B.cond` site at the `b.eq`, the `RET`
site at the return, and `siteReg` at the register steps.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.LineCert
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Release.Export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open Push (rdv rdv_eq)

/-- The word at trace step `k`. -/
abbrev words (k : Nat) : BitVec 32 := word (idx k)

/-- The LDP site at a limb-pair load `ldp xT, xT2, [x0, #off]`. -/
def siteLimbs (k : Nat) (x : Forms.LoadStore.LdpOffset.Fields) (off : BitVec 64) (u : State) :
    Prop :=
  siteLdpB (words k) x (rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + off))
    (rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + off + 8#64)) u

/-- **Segment A's sites**, per trace step. -/
def Site : Nat → State → Prop
  | 0 => siteLimbs 0 x0 8#64
  | 1 => siteLimbs 1 x1 24#64
  | 2 => siteLimbs 2 x2 40#64
  | 6 => siteLimbs 6 x6 56#64
  | 12 => Step.siteBcond (words 12)
  | 13 => siteStpPre (words 13) x15
  | 14 => siteStoreUB (words 14) Forms.LoadStore.StrImmU.form.seeIndex 64 31#5 16#64
  | 15 => siteStpOff (words 15) x17
  | 16 => siteStpOff (words 16) x18
  | 23 => siteBl (words 23)
  | k => siteReg (words k)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
