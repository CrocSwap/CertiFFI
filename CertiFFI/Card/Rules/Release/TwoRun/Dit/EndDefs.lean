/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Defs
public import IsaWitness.ModelIface.Step.Export.UserCycleEvents
public import CertiFFI.Card.Rules.Release.Export.KitL1Step
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrameV1
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- The usual nonsecure EL0 software-step route, only when the epilogue uses it. -/
structure EndReady (s : State) : Prop where
  straight : Register.__BranchTaken.get s.regs = false
  enc : Register.__ThisInstrEnc.get s.regs = .__A64
  noIT : Register.ShouldAdvanceIT.get s.regs = false
  route : Register.ShouldAdvanceSS.get s.regs = true →
    featureAt s.regs .FEAT_RME = false ∧ haveEL s.regs EL3 = true ∧
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1

/-- Everything read by the routing and PC rules after the instruction body. -/
structure Controls (r q : Regs) : Prop where
  feature : q.FeatureImpl = r.FeatureImpl
  bank : q.bank_BitVec_64 = r.bank_BitVec_64
  el : q.PSTATE.EL = r.PSTATE.EL
  spe : Register.SPESampleInFlight.get q = Register.SPESampleInFlight.get r
  enc : q.__ThisInstrEnc = r.__ThisInstrEnc
  it : q.ShouldAdvanceIT = r.ShouldAdvanceIT
  ss : q.ShouldAdvanceSS = r.ShouldAdvanceSS

/-- Start at the execution boundary. Instruction fetch is outside this event interval. -/
structure Retired (o : Op) (s t : State) : Prop where
  finish : SyncEnd (o.result s) t
  pc : t.regs._PC = s.regs._PC + 4#64
  events : Leak.eventDelta s t = []
  mem : t.mem = s.mem
  tags : t.tags = s.tags
  gpr : t.regs.gpr = (o.result s).regs.gpr
  dit : t.regs.PSTATE.DIT = (o.result s).regs.PSTATE.DIT
  flags : t.regs.PSTATE.N = (o.result s).regs.PSTATE.N ∧
    t.regs.PSTATE.Z = (o.result s).regs.PSTATE.Z ∧
    t.regs.PSTATE.C = (o.result s).regs.PSTATE.C ∧
    t.regs.PSTATE.V = (o.result s).regs.PSTATE.V

end CertiFFI.Card.Rules.Release.TwoRun.Dit
