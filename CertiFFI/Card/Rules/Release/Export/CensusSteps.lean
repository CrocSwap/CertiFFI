/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CensusSteps
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
public import CertiFFI.Card.Rules.Release.Export.ExcCallOk
public import CertiFFI.Card.Rules.Release.Export.RetryScope357
public import CertiFFI.Card.Execution.Cycle.Export.Core
public import IsaWitness.Cycle.Export.S3Census
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S
open IsaWitness.Release.Export.Assumptions.WordPremises357S
open CertiFFI.Card.Execution.Memory.Translation.Scope357
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
open CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Std.Cycle.InstrFrame CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.ModelIface.Arch.S3Fetch
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
  s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
