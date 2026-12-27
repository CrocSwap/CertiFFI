/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.Entry.ResetRun
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.SeeProjectionCore
public import CertiFFI.Card.Execution.Assumptions.Premises

open IsaWitness.Release.Export.Assumptions (RunPremises)
open IsaWitness.Release.Export.Proof.Entry (RunStatePremises)
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
open CertiFFI.Card.Execution.Assumptions
namespace CertiFFI.Card.Execution.Proof.Entry
open IsaWitness.Cycle.Proof.User.Entry
set_option autoImplicit false

/-- **D306 `ResetRun`**: the next cycle starts with the `SEE` latch reset (`< 0`), preserving
all `RunPremises` fields. -/
theorem runPremises_of_state_reset (t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (st : RunStatePremises t) (ha : ifetchAcc t = some acc)
    (haccReset : ifetchAcc (resetSeeState t) = ifetchAcc t)
    (ht : FetchTranslationOutcome (resetSeeState t) t.regs._PC c acc)
    (hr : (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
      t.regs._PC).residuals = []) :
    RunPremises (resetSeeState t) c acc :=
  ⟨st.el0, st.aarch64, by rw [resetSeeState_see]; decide, st.noTx,
    haccReset.trans ha, ht, hr, st.hnoReset, st.hnoIllegal⟩

end CertiFFI.Card.Execution.Proof.Entry
