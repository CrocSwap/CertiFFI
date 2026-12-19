/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunchStart
/-!
# IsaWitness.Release.Export.T3NLaunchPage0

Page-view check chunks 0-3 (offsets `0x0`-`0x3ff`) of `T3NLaunchOff.chkPage`, split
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
theorem pageChk0 : (List.range' (0 * 0x100) 0x100).all
    (fun i => chkC i (cfgAt launch 0#64)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem pageChk1 : (List.range' (1 * 0x100) 0x100).all
    (fun i => chkC i (cfgAt launch 0#64)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem pageChk2 : (List.range' (2 * 0x100) 0x100).all
    (fun i => chkC i (cfgAt launch 0#64)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem pageChk3 : (List.range' (3 * 0x100) 0x100).all
    (fun i => chkC i (cfgAt launch 0#64)) = true := by
  decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
