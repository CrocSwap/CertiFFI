/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FetchOracle
public import IsaWitness.ModelIface.Step.Export.UserFetchOracle
public import CertiFFI.Card.Execution.Release.Export.WordDescFrame

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate

namespace CertiFFI.Card.Execution.Memory.Translation
set_option autoImplicit false

/-- The full instruction fetch descriptor depends on the oracle even for identical
registers, memory and draw counts. The translation projection agrees in this pair. -/
theorem fetch_oracle_counterexample :
    ∃ s t : State, t.regs = s.regs ∧ t.mem = s.mem ∧ t.choiceOcc = s.choiceOcc ∧
      t.choiceState ≠ s.choiceState ∧ ifetchAcc t ≠ ifetchAcc s ∧
      (ifetchAcc t).map (fun a => accessOf a true) =
        (ifetchAcc s).map (fun a => accessOf a true) :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FetchOracle.counterexample

/-- Registers fix the translation access in scope. Sharing the oracle and the
occurrence index at site 769 fixes the entire descriptor. -/
theorem fetch_oracle_frame {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (sc : InScope s va acc c) (regs : t.regs = s.regs) :
    (ifetchAcc t).map (fun a => accessOf a true) =
      (ifetchAcc s).map (fun a => accessOf a true) ∧
    (t.choiceState = s.choiceState → t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0 →
      ifetchAcc t = ifetchAcc s) :=
  fetch_regs sc regs

end CertiFFI.Card.Execution.Memory.Translation
