/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Translation.Scope357.Inventory
public import IsaWitness.Cycle.Export.S7
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.Forms.Export
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Release.Export.InstructionFacts.FormsStepAll
public import IsaWitness.ModelIface.Core.Export.MemCallAcc

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Instruction.Translation.Scope357
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Execution.Memory.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000


open IsaWitness.Std.SummaryPhase0

abbrev quiet : Prog → Prop :=
  (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)

theorem forms : IsaWitness.Forms.Open @CensusEncQV2 quiet where
  step := IsaWitness.Release.FormsStepAll.formsStep_all
  callArgs_ok := by
    haveI := IsaWitness.ModelIface.Core.Export.memCallAccFacts
    exact IsaWitness.Forms.Export.CallArgs.callArgs_ok
  viewQuiet_ok := IsaWitness.Forms.Export.ViewQuiet.viewQuiet_ok

def inventory : IsaWitness.Forms.Api.Instance @CensusEncQV2 quiet :=
  haveI := missingSysStep_inst
  haveI := forms
  IsaWitness.Forms.Export.Inventory.fullInstance
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet)) rfl

/-- Every reached word satisfying the structural exclusions gives scoped calls,
including the case where classification retries above the current SEE index. -/
theorem runScope_of_word357S (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State)
    (hcanon : ∀ f w, inv f = some w → inventory.inventory f = some w)
    (hword : ∀ sF sX drawn w, ReachExec s sF sX drawn w → WordOK357S w) :
    S3RunScope real @LandScopeQ357S inv s := by
  intro sF sX sExec drawn w d cs hR hE
  have henc : d.witness.spec.encode d.fields = w := by
    rcases hE.2.2 with ⟨h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩
    · exact IsaWitness.Export.S7.classifySound inv w d h
    · exact classifyAbove_sound inv _ w d h
  have hw := hword sF sX drawn w hR
  rw [← henc] at hw
  obtain ⟨f, W, hi, x⟩ := d
  exact scoped_instance inventory rfl f W (hcanon f W hi) cs hE.1 real x hw


end CertiFFI.Card.Execution.Memory.Translation.Scope357
