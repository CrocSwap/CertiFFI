/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.WordScope357
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUserOk
/-!
# `S3RetryScope` from the word exclusions (M1a P5-5a, Doug D1746)

`retryScope_of_word357S`: the SEE-retry first pass (the program of `classify`'s form) meets the S3
call scope `@LandScopeQ357S` at every call, for every reached word satisfying the structural
exclusions `WordOK357S`. The twin of `Scope357.runScope_of_word357S`, for `CycleKeepsUserOk`'s
`S3RetryScope` hypothesis (sve-v 1cb8c8b48).
-/
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Memory.Translation.Scope357
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
namespace CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357
set_option autoImplicit false

/-- Every reached word satisfying the structural exclusions gives scoped calls on the SEE-retry
first pass. -/
theorem retryScope_of_word357S (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (s : State) (hcanon : ∀ f w, inv f = some w → inventory.inventory f = some w)
    (hword : ∀ sF sX drawn w, ReachExec s sF sX drawn w → WordOK357S w) :
    S3RetryScope real @LandScopeQ357S inv s := by
  intro sF sX drawn w d0 c0 hR hcl hc0 _
  have henc : d0.witness.spec.encode d0.fields = w :=
    IsaWitness.Export.S7.classifySound inv w d0 hcl
  have hw := hword sF sX drawn w hR
  rw [← henc] at hw
  obtain ⟨f, W, hi, x⟩ := d0
  exact scoped_instance inventory rfl f W (hcanon f W hi) c0 hc0 real x hw

end CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357
