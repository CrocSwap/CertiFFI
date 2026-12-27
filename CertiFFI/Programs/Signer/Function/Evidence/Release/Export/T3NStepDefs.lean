/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NPageDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NReadyDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NWordsDefs

open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open Sail ArmFull ArmFull.Functions

structure Point (s : State) : Prop where
  page : Page s
  fp : s.regs.gpr[29] = 0#64
  bt : s.regs.PSTATE.BTYPE = 0#2
  bn : Register.BTypeNext.get s.regs = 0#2
  quiet : QuietPend (seeReset s).regs

structure Step (real : Type) [SailReal real] (s t : State) : Prop where
  run : UserCycle real fullInventory s t
  carry : Carry s t
  post : Point t
  pre : Point s
  desc : descOk s.regs._PC = true
  start : ∃ c acc f w, Start real fullInventory s c acc w f ∧ Initial w ∧
    NoUpdate (seeReset s) c acc

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
