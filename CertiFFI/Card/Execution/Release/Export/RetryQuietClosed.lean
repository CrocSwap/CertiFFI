/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.RetryQuietClosed
public import IsaWitness.Release.Export.RetryJoin
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

/-! # User Lane L2 (`#131` `RetryQuietJoin`): Sail-closed retry path with empty V3 data trace -/

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2 IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.ModelIface.Step.Leak.L3A
open IsaWitness.Std.Leak (dataVATraceV3 eventDelta)
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.RetryQuietClosed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

end CertiFFI.Card.Execution.Release.Export.RetryQuietClosed
end
