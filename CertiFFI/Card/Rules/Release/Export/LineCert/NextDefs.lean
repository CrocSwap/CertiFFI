/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.FormInventory

@[expose] public section

open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof

open IsaWitness.Release

open IsaWitness.Std.Release
namespace CertiFFI.Card.Rules.Release.Export.LineCert

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The static facts of a line word (decided per word): classified to a form of the full
inventory, no LDXP-overlap / IMPDEF system / ESB word, `WordOK357S`, every SEE re-decode in the
full inventory, and no LS64 form either way. -/
def WordStatic (w : BitVec 32) : Prop :=
  (∃ k, classifyForm w = some k ∧ (IsaWitness.Release.Export.FormInventory.fullInventory k).isSome) ∧
  LdxpOverlap128Word w = false ∧ ImpDefSysWord w = false ∧ EsbWord w = false ∧
  WordOK357S w ∧
  (∀ f0 f, classifyForm w = some f0 → classifyFormAbove f0.seeIndex w = some f →
    (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome = true) ∧
  (∀ f, classifyForm w = some f → f ∉ ls64Forms) ∧
  (∀ see f, classifyFormAbove see w = some f → f ∉ ls64Forms)

section Next
end Next
end CertiFFI.Card.Rules.Release.Export.LineCert
