/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Quiet
/-!
# `Release.TwoRun.CalleeSummary.Step.Common`: what every trace step keeps (D2309)

`cycle_common`: an in-scope user cycle from a rebuild `Start` (the word's `rebuildAvoid` check)
keeps, between the cycle starts `seeReset s` and `seeReset t`: the configuration at every VA,
`ReadDescDisjoint`, `WriteNoAlias` of any footprint, the code image (given its bytes kept), and
`QuietPend`. From `cycle_hops`, the `Hop` lemmas and `quiet_keep`; no form-specific reasoning.
-/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitMem (WriteNoAlias)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
set_option autoImplicit false

/-- **What every in-scope user cycle keeps.** -/
theorem cycle_common [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hc : UserCycle real inv s t) :
    (∀ x, cfgAt (seeReset t) x = cfgAt (seeReset s) x) ∧
    (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s) →
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset t)) ∧
    (∀ va n, WriteNoAlias (seeReset s) va n → WriteNoAlias (seeReset t) va n) ∧
    (∀ (base : BitVec 64) (len : Nat) (img : Nat → BitVec 8),
      (∀ i < len, el0ReadByte? (seeReset t) (base + BitVec.ofNat 64 i) =
        el0ReadByte? (seeReset s) (base + BitVec.ofNat 64 i)) →
      CodeImg (seeReset s) base len img → CodeImg (seeReset t) base len img) ∧
    (QuietPend s.regs → QuietPend t.regs) := by
  obtain ⟨sX, h1, h2⟩ := cycle_hops B hav hc
  exact ⟨fun x => (h2.2 x).trans (h1.2 x), fun h => h2.rdd (h1.rdd h),
    fun _ _ h => h2.wna (h1.wna h), fun _ _ _ hb h => CodeImg.keep h1 h2 hb h,
    quiet_keep B hav hc⟩

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
