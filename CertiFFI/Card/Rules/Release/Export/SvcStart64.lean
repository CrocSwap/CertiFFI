/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.SvcWord64
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Svc64 (fetchHyp svcAlts)
open IsaWitness.Release.Export.Assumptions (ChipPremises RunPremises)
public section
open OSWitness.Deploy.Execution.Assumptions
open ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Cycle.Proof.User
namespace CertiFFI.Card.Rules.Release.Export.Svc64
set_option autoImplicit false
set_option maxRecDepth 8192
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-- The observed SVC supplies its own word premises on every successful
translation alternative, even away from simulated program steps. -/
theorem start {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {canon : InventoryWitnesses} (total : ∀ f, f ∉ excludedForms → (canon f).isSome)
    (chip : ChipPremises s) (os : OsMaintainedPremises s) (run : RunPremises s c acc)
    (ls : featureAt s.regs .FEAT_LS64 = false)
    (word : Boundary.cycleSvcWord s ≠ none) :
    L1CycleStartPremises357S canon canon s c acc := by
  have all := svcAlts (fetchHyp chip os run) word
  refine ⟨chip,os,⟨⟨?_,?_,?_,?_,?_,?_,fun _ _ h => h⟩,?_⟩,run⟩
  · intro alt mem pa a g p ok f cl
    rw [classifyForm_svc (all alt mem ok)] at cl
    cases cl
    exact total _ (by decide)
  · intro alt mem pa a g p ok
    rw [classifyForm_svc (all alt mem ok)]
    exact Option.some_ne_none _
  · intro alt mem pa a g p ok
    exact (valid (all alt mem ok)).1.1.2.1
  · intro alt mem pa a g p ok
    exact (valid (all alt mem ok)).1.1.1
  · intro alt mem pa a g p ok esb
    rw [(valid (all alt mem ok)).2] at esb
    contradiction
  · intro enabled
    rw [ls] at enabled
    contradiction
  intro alt mem pa a g p ok
  exact (valid (all alt mem ok)).1

#print axioms start
end CertiFFI.Card.Rules.Release.Export.Svc64
