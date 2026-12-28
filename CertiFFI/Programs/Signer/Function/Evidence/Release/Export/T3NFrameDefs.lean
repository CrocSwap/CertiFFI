/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NWordsDefs
public import CertiFFI.Card.Rules.Release.Export.Advance
public import CertiFFI.Card.Rules.Release.Export.GicPendingMono
public import CertiFFI.Card.Rules.Release.Export.S3RebuildFromFrame
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Execution.Release.Export.TripleRun

open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Forms.Impl
open IsaWitness.Release CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame
open Sail ArmFull ArmFull.Functions

structure Carry (s t : State) : Prop where
  ctrl : Agree rebuildLocs (seeReset s).regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  mem : t.mem = s.mem
  btype : t.regs.PSTATE.BTYPE = Register.BTypeNext.get s.regs
  fp : s.regs.gpr[29] = 0#64 → t.regs.gpr[29] = 0#64

def NoUpdate (s : State) (c : Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts, alt.update = none

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
