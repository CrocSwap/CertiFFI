/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.CallContract
public import CertiFFI.Card.Rules.Cycle.Interface.CallContractV2
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.UserView.Interface.Abi

@[expose] public noncomputable section

open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call

open CertiFFI.Card.Rules.Std.Cycle.Call.CallView
open CertiFFI.Card.Rules.Std.Cycle.Call.CallViewW

namespace CertiFFI.Card.Rules.Release.Export.UserCallView
open IsaWitness.Std
open IsaWitness.Std.UserView

open IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Std.Cycle.Call IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- **The EL0 call view of a state.** -/
def userCallView (y : State) : CallViewW :=
  { pc := y.regs._PC
    sp := y.regs.SP_EL0
    gpr := fun i => y.regs.gpr[i]
    vlow := fun i => (y.regs._Z[i]).extractLsb' 0 128
    fpcr := y.regs.FPCR
    dit := y.regs.PSTATE.DIT
    ssbs := y.regs.PSTATE.SSBS
    mem := el0ReadByte? y
    readable := fun va => (el0ReadPA? y va).isSome
    exec := fun va => (el0FetchPA? y va).isSome
    tpidr := y.regs.bank_BitVec_64 .TPIDR_EL0
    writable := fun va => (el0Write? y va).isSome }

end CertiFFI.Card.Rules.Release.Export.UserCallView
