/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Chip
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open Sail ArmFull ArmFull.Functions
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private abbrev testState (bt : ProgramWitness.Boot) := initial bt ∅

theorem reset (m : Memory) : seeReset (initial bt m) = initial bt m := by
  have h : (initial bt m).regs.bank_Int .SEE = -1 := rfl
  have e : Register.SEE.set (-1) (initial bt m).regs = (initial bt m).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem controls (m : Memory) : IsaWitness.Release.EntryScopeFields (initial bt m) := by
  have h : IsaWitness.Release.EntryScopeFields (testState bt) := by constructor <;> cases bt <;> decide +kernel
  exact ⟨h.enSpm, h.pmuSw, h.tdcc⟩

theorem emulator (m : Memory) : ModelEmulatorOff (initial bt m) := by
  have h : ModelEmulatorOff (testState bt) := by unfold ModelEmulatorOff; cases bt <;> decide +kernel
  exact h

theorem user (m : Memory) : IsaWitness.Release.Export.CycleKeepsUserOk.userP (initial bt m) := by
  have h : IsaWitness.Release.Export.CycleKeepsUserOk.userP (testState bt) := by unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP; cases bt <;> decide +kernel
  exact h

theorem entryRun (m : Memory) : IsaWitness.Release.Export.S3RebuildStart.EntryRun (initial bt m) := by
  have taken : (match (testState bt).regs.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by cases bt <;> decide +kernel
  have hb : BttNotReset (testState bt).regs := by
    intro h
    rw [h] at taken
    cases taken
  have neg : Register.SEE.get (testState bt).regs < 0 := by cases bt <;> decide +kernel
  exact ⟨rfl, rfl, neg, .inr rfl, hb, rfl⟩

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
