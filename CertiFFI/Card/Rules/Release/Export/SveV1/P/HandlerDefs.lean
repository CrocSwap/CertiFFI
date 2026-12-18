/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Cycle.Interface.CycleStmt

public section
open IsaWitness.ModelIface.Model

open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1

open IsaWitness.Std.UserView IsaWitness.Std.Cycle
set_option autoImplicit false

structure HandlerExit (s : State) (idx : Int) (ex : exception) (z : State) : Prop where
  frame : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true →
    CycleSynchronousEntryConfig z.regs ∧ KernelMaintainedCfg z.regs
  undefined : IsExceptionTaken ex ≠ true →
    ex = .Error_Undefined () ∧ z.regs = Register.SEE.set idx s.regs
  elevated : IsExceptionTaken ex = true → z.regs.PSTATE.EL ≠ EL0

end CertiFFI.Card.Rules.Std.SveV1
