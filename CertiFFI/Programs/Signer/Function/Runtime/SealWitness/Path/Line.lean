/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Progress
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
theorem Ready.line {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) {site : State → Prop} (hs : site (seeReset s))
    (bt : s.regs.PSTATE.BTYPE = 0#2)
    (oa : ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56) :
    LineCert.Ready I₀ rfl (real := Rat) fullInventory (fun _ => w) (fun _ => site) 0 (seeReset s) := by
  obtain ⟨c, acc, f, B⟩ := r.start
  obtain ⟨b0, b1, b2, b3, eq, code⟩ := r.code
  have fw : fetchWord? (seeReset s) s.regs._PC = some w := by
    rw [r.atPC, ← eq]
    exact CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code code
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  exact ⟨c, acc, H, B.hcs, B.hWR, B.hRS, hfw_of_fetch B.hfetch, r.el, hs, B.hRT,
    B.hK, B.hP, ⟨f, B.hfetch⟩, fw, r.atPC.symm ▸ r.aligned, r.next, oa, bt⟩

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
