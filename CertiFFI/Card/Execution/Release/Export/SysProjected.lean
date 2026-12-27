/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SysProjected
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.SysInstrProjection
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
public section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
