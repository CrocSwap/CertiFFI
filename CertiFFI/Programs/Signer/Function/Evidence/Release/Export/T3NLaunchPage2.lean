/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunchStart
/-!
# IsaWitness.Release.Export.T3NLaunchPage2

Page-view check chunks 8-11 (offsets `0x800`-`0xbff`) of `T3NLaunchOff.chkPage`, split
into four modules so they build in parallel (`chkC`, `decide +kernel`, 256 offsets each).
-/
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

set_option maxRecDepth 20000 in
theorem pageChk8 : (List.range' (8 * 0x100) 0x100).all
    (fun i => chkC i (cfgAt launch 0#64)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem pageChk9 : (List.range' (9 * 0x100) 0x100).all
    (fun i => chkC i (cfgAt launch 0#64)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem pageChk10 : (List.range' (10 * 0x100) 0x100).all
    (fun i => chkC i (cfgAt launch 0#64)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem pageChk11 : (List.range' (11 * 0x100) 0x100).all
    (fun i => chkC i (cfgAt launch 0#64)) = true := by
  decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
