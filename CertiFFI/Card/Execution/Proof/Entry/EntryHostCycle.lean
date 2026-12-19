/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Entry.SvcNoRetry
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.User.Syndrome
open CertiFFI.Card.Execution.Proof
namespace CertiFFI.Card.Execution.Proof.Entry
set_option autoImplicit false

/-- **M2 `entryHostPC_of_cycle` join**: host SVC PC receipt holds vacuously on non-SVC words
and from the SVC form-entry witness on SVC words. -/
theorem entryHostPC_of_svc_branch {s t : State}
    (hSvc : Boundary.cycleSvcWord s ≠ none → EntryHostPC s t) :
    EntryHostPC s t := by
  intro host ec hw
  exact hSvc hw host ec hw

/-- **M2 `entryOffset_of_cycle` join**: combines the non-SVC exact-projection branch with the
SVC entry branch into `EntryOffset s t`. -/
theorem entryOffset_of_cycle_branches {s t : State}
    (hOther : Boundary.cycleSvcWord s = none → projRegs t = projRegs s)
    (hSvc : Boundary.cycleSvcWord s ≠ none → EntryOffset s t) :
    EntryOffset s t := by
  by_cases hs : Boundary.cycleSvcWord s = none
  · exact entryOffset_of_exact (hOther hs)
  · exact hSvc hs

/-- **M1 `entryOffsetFP_of_cycle` join**: combines a non-SVC `ProjEndFP` branch (exact or
trapped-FP cumulative-flag-only exit) with the SVC entry branch into `EntryOffsetFP s t`. -/
theorem entryOffsetFP_of_cycle_branches {s t : State}
    (hOther : Boundary.cycleSvcWord s = none → ProjEndFP s t)
    (hSvc : Boundary.cycleSvcWord s ≠ none → EntryOffset s t) :
    EntryOffsetFP s t := by
  by_cases hs : Boundary.cycleSvcWord s = none
  · rcases hOther hs with hExact | ⟨hTrap, hFp⟩
    · exact .inl (entryOffset_of_exact hExact)
    · exact .inr ⟨hs, hTrap, hFp⟩
  · exact .inl (hSvc hs)

end CertiFFI.Card.Execution.Proof.Entry
