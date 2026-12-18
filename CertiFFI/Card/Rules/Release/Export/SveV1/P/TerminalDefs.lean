/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Step.Interface.Ready

public section
open IsaWitness.ModelIface.Model
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1

open IsaWitness.Std.UserView

set_option autoImplicit false

inductive TerminalExit (s : State) (idx : Int)
    (result : EStateM.Result (Sail.Error exception) State Unit) : Prop
  | normal (t : State) (ran : result = .ok () t) (btt : BttNotReset s.regs → BttNotReset t.regs)
  | undef (t : State) (ran : result = .error (.User (.Error_Undefined ())) t)
      (same : t.regs = Register.SEE.set idx s.regs)
  | taken (t : State) (ran : result = .error (.User (.Error_ExceptionTaken ())) t)
      (btt : BttNotReset s.regs → BttNotReset t.regs) (upper : t.regs.PSTATE.EL ≠ EL0)

end CertiFFI.Card.Rules.Std.SveV1
