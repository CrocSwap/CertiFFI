/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.S3RebuildStart (EntryRun)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_S3Fetch missingSysValid s3V2Top_Facts s3V2Top_Leaves step_StepFacts)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.LineCert CertiFFI.Card.Execution.Release.Export.Retry
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
attribute [local instance] missingSysValid s3V2Top_Facts s3V2Top_Leaves step_StepFacts arch_S3Fetch

/-- Build the first cycle of a callee directly from its entry facts. -/
theorem entryReady {real : Type} [SailReal real] [SailReal.Laws real]
    {C : Summary} {s : State} (facts : EntryFacts real fullInventory C)
    (pc : s.regs._PC = C.entry) (pre : C.Pre s)
    (chip : ChipPremises (seeReset s)) (os : OsMaintainedPremises (seeReset s))
    (run : EntryRun (seeReset s)) (scope : CfgScope (seeReset s))
    (emu : ModelEmulatorOff (seeReset s)) (usr : userP (seeReset s))
    (ls : featureAt (seeReset s).regs .FEAT_LS64 = false)
    (bn : Register.BTypeNext.get (seeReset s).regs = 0#2)
    (bt : (seeReset s).regs.PSTATE.BTYPE = 0#2) :
    Ready I0 rfl (real := real) fullInventory C.words C.Site 0 (seeReset s) := by
  obtain ⟨⟨e0,e1,e2,e3,word,N⟩,site⟩ := facts s pc pre
  obtain ⟨c,a,f,B⟩ := start_of_entry (real := real) chip os run scope emu usr N
    (fun h => by rw [ls] at h; cases h) (fun _ _ h => h)
  have here := site c a f (word ▸ B) bt
  exact ready_of_start I0
    rfl fullInventory C.words C.Site 0 s B word N here bn bt

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
