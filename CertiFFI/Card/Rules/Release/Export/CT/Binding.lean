/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Interface.CT.V1
public import CertiFFI.Card.Execution.Release.Export.Retry
import CertiFFI.Card.Execution.Cycle.Export.Core

public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem load :
    classifyForm 0xf9400020#32 =
      some .ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned :=
  by decide +kernel

private theorem ret :
    classifyForm 0xd65f03c0#32 = some .ret_aarch64_instrs_branch_unconditional_register :=
  by decide +kernel

theorem binding (l : Layout) : Bound fullInventory l := by
  haveI := missingSysStep_inst
  haveI := formsOpen
  have total : ∀ f, f ∉ excludedForms → (fullInventory f).isSome :=
    IsaWitness.Forms.Export.Inventory.canon_total
      (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet)) rfl
  intro i _
  have hc : classifyForm (word l i) = some (form l i) := by
    unfold word form
    split
    · exact load
    · exact ret
  have hin : form l i ∉ excludedForms := by
    unfold form
    split <;> decide
  obtain ⟨d, hd⟩ := classify_of_word fullInventory (word l i) (by rw [hc]; simp) (by
    intro f hf
    rw [← Option.some.inj (hc.symm.trans hf)]
    exact total _ hin)
  exact ⟨d, hd, Option.some.inj ((IsaWitness.Cycle.Proof.User.classify_form hd).symm.trans hc)⟩

end CertiFFI.Card.Rules.Release.CT
