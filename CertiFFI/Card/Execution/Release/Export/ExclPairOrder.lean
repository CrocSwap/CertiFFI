/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ExclPairOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.ExclReads
public import IsaWitness.Release.Export.ProfileExclusive
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Release.Export.ExclPairSuccess
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Instruction.Syndrome
open IsaWitness.Forms IsaWitness.Forms.Impl
open LoadStore.Exclusive ExclPairLoad ExclStoreCU BranchOrder
open IsaWitness.Release.Export.Profile
namespace PairOrder
open IsaWitness.Std.Translate.Proof

end PairOrder
end CertiFFI.Card.Execution.Release.Export.Faults
