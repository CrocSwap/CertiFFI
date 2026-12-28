/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import CertiFFI.Card.Rules.Cycle.Interface.CallContract
public import IsaWitness.Release.Export.AbiProjection
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.UserView.Interface.Abi

open IsaWitness.Release.Export.SvebAbiView (abiView)
open IsaWitness.Release.Export.SvebAbiView
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call

open CertiFFI.Card.Rules.Std.Cycle.Call.CallView

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CallView
open IsaWitness.ModelIface.Model
open IsaWitness.Std CertiFFI.Card.Rules.Std.Cycle.Call
open IsaWitness.Std.UserView.Abi IsaWitness.Release.Export.SvebAbiView
@[expose] public section

/-- The call view of a model state: `abiView` and the raw TPIDR_EL0. -/
noncomputable def callView (s : State) : CallView :=
  { abiView s with tpidr := Register.TPIDR_EL0.get s.regs }

/-- A view with the word `0x94000002` (`BL #8`) at PC 0. -/
def bl8View : CallView where
  pc := 0
  sp := 0
  gpr := fun _ => 0
  vlow := fun _ => 0
  fpcr := 0
  dit := 0
  ssbs := 0
  mem := fun va => if va = 0 then some 0x02 else if va = 3 then some 0x94 else some 0
  readable := fun _ => true
  exec := fun _ => true
  tpidr := 0

/-- A call state with all-zero fields except PC and X30. -/
def entryView (pc ret : VA) : CallView where
  pc := pc
  sp := 0
  gpr := fun i => if i = 30 then ret else 0
  vlow := fun _ => 0
  fpcr := 0
  dit := 0
  ssbs := 0
  mem := fun _ => none
  readable := fun _ => false
  exec := fun _ => false
  tpidr := 0

/-- The step that returns to X30 at once and bumps TPIDR_EL0. -/
def badRetStep (v w : CallView) : Prop :=
  w = { v with pc := v.gpr 30, tpidr := v.tpidr + 1 }

/-- The step that returns to X30 at once. -/
def retStep (v w : CallView) : Prop := w = { v with pc := v.gpr 30 }

/-- The step that stays put. -/
def loopStep (v w : CallView) : Prop := w = v

end
end CertiFFI.Card.Rules.Release.Export.CallView
