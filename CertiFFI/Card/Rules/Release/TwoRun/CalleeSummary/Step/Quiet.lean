/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import CertiFFI.Card.Rules.Release.Export.GicPendingMono
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
/-!
# `Release.TwoRun.CalleeSummary.Step.Quiet`: no pending interrupt across a cycle (D2309)

`quiet_keep`: an in-scope user cycle from a rebuild `Start` (with the word's rebuild-avoid check)
keeps `QuietPend`: `HCR_EL2` is among the rebuild locations (`next_agree`,
`CardJoinKit.host_of_rebuildAgree`) and the GIC pending interrupt only clears
(`GicPendingMono.instrCycle_gicPendingMono`). The argument of `D2049.LineCertS3.keep1`, for any
word.
-/
open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false

/-- **`QuietPend` across an in-scope user cycle.** -/
theorem quiet_keep {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {u t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv u c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hc : UserCycle real inv u t) (hq : QuietPend u.regs) : QuietPend t.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hag := next_agree B hav hc
  have hc0 : ∃ c1, Translate.cfgAt (seeReset u) (seeReset u).regs._PC = some c1 := by
    rcases B.H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨_, hs.cfg⟩
  obtain ⟨c1, hc1⟩ := hc0
  obtain ⟨-, hhcr, -⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc1 hag
  have hh : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get u.regs := hhcr
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨?_, by rw [hh]; exact hq2⟩
  rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono hc with h | h
  · exact h
  · rw [h]; exact hq1

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
