/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserEntry
public import IsaWitness.Cycle.Export.InstructionData.EpilogueConditions

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false

def FpStop (p : Prog) : Prop :=
  ∀ {x s : State}, ExecW x s → ∀ {e t}, p.run s = .error (.User e) t →
    e = .Error_ExceptionTaken () ∧ CycleEpilogueReady t ∧ fpTrapExit t ∧
      ProjRegsFP (projRegs s) (projRegs t)

end CertiFFI.Card.Execution.Release.Export.Access
