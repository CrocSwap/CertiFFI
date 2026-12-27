/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MappedLoadBytes
public import IsaWitness.Release.Export.MappedLoadWalk
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak IsaWitness.Std.Leak.TypedMem IsaWitness.Std.Leak.V3Scope
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Card.Execution.Release.Export.MappedLoad
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

end CertiFFI.Card.Execution.Release.Export.MappedLoad
