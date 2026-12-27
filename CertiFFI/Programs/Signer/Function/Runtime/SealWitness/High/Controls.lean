/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Chip
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open Sail ArmFull ArmFull.Functions
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private abbrev testState := start ∅

theorem reset (m : Memory) : seeReset (start m) = start m := by
  have h : (start m).regs.bank_Int .SEE = -1 := rfl
  have e : Register.SEE.set (-1) (start m).regs = (start m).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem controls (m : Memory) : IsaWitness.Release.EntryScopeFields (start m) := by
  have h : IsaWitness.Release.EntryScopeFields (testState) := by constructor <;> decide +kernel
  exact ⟨h.enSpm, h.pmuSw, h.tdcc⟩

theorem emulator (m : Memory) : ModelEmulatorOff (start m) := by
  have h : ModelEmulatorOff (testState) := by unfold ModelEmulatorOff; decide +kernel
  exact h

theorem user (m : Memory) : IsaWitness.Release.Export.CycleKeepsUserOk.userP (start m) := by
  have h : IsaWitness.Release.Export.CycleKeepsUserOk.userP (testState) := by unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP; decide +kernel
  exact h

theorem entryRun (m : Memory) : IsaWitness.Release.Export.S3RebuildStart.EntryRun (start m) := by
  have taken : (match (testState).regs.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by decide +kernel
  have hb : BttNotReset (testState).regs := by
    intro h
    rw [h] at taken
    cases taken
  have neg : Register.SEE.get (testState).regs < 0 := by decide +kernel
  exact ⟨rfl, rfl, neg, .inr rfl, hb, rfl⟩

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
