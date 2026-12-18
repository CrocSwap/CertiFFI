/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserDefs
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims

@[expose] public noncomputable section

open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk

namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open Sail Sail.ConcurrencyInterfaceV1 ArmFull

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
set_option autoImplicit false

/-- The call-site locations beyond `cfgLocs` and `midLocs`. -/
def ctxLocs : List Loc := [.bBitVec_32 ._EDSCR, .field .«__ThisInstrEnc», .pstate .EL]

/-- The program frame list. -/
def avoidLocs : List Loc := cfgLocs ++ midLocs ++ ctxLocs

/-- The call-site precondition. -/
def userPcall (s : State) : Prop :=
  userP s ∧ CensusReady s.regs ∧ Debug.Off s ∧ Debug.UserCtx s ∧ ExecFrame s.regs ∧
    NonSecureCycle s.regs ∧ KernelMaintainedCfg s.regs

section Det
end Det
section Main
end Main
end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
