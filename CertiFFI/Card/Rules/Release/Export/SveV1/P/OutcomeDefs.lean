/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Cycle.Export.InstructionData.EpilogueConditions
public import IsaWitness.ModelIface.Step.Interface.Ready

public section
open IsaWitness.ModelIface.Model
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1

open IsaWitness.Std.UserView
set_option autoImplicit false

inductive RegisterExit (result : EStateM.Result (Sail.Error exception) State Unit) : Prop
  | normal (t : State) (ran : result = .ok () t) (ready : CycleExecReady t)
  | undef (t : State) (ran : result = .error (.User (.Error_Undefined ())) t)
      (ready : CycleExecReady t)
  | taken (t : State) (ran : result = .error (.User (.Error_ExceptionTaken ())) t)
      (ready : CycleEpilogueReady t)

end CertiFFI.Card.Rules.Std.SveV1
