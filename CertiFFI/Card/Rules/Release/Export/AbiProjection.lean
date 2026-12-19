/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.Abi
public import IsaWitness.Arch.Interface.UserView

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.SvebAbiView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- A0: the ABI view of a state. -/
noncomputable def abiView (s : State) : View where
  pc := (projRegs s).pc
  sp := (projRegs s).sp
  gpr := (projRegs s).gpr
  vlow := (projRegs s).vlow
  fpcr := (projRegs s).fpControl
  dit := s.regs.PSTATE.DIT
  ssbs := s.regs.PSTATE.SSBS
  mem := projMem s
  readable := fun va => (el0ReadPA? s va).isSome
  exec := fun va => (el0FetchPA? s va).isSome

end CertiFFI.Card.Rules.Release.Export.SvebAbiView
