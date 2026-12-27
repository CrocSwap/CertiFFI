/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.GuardActual
public import IsaWitness.Release.Export.DirectExitFacts
public import IsaWitness.Release.Export.FpRoute
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
public import IsaWitness.Release.Export.IntegralExit
public import IsaWitness.Release.Export.SimdIntegralExit
public import IsaWitness.Release.Export.CheckedFpCompare
public import IsaWitness.Release.Export.CheckedFpWidth
public import IsaWitness.Release.Export.SimdScaledExit
public import IsaWitness.Release.Export.CheckedFpImm
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3Undef

public noncomputable section
open IsaWitness.Release.Export.Access (checkedFpCompareSign checkedFpImm checkedFpIntegral checkedFpSimdIntegral checkedFpWidth checkedSimdScaled formsFpCompareSign formsFpIntegral formsFpSimdIntegral formsFpWidth formsSimdScaled fpEntry trapProjection)
open IsaWitness.Release.Export.Faults (formsFpImm)
open IsaWitness.Release.Export.Access (AccessExit CheckedAccess TrapProjection)
open IsaWitness.Release.Export.Faults (availableEL2)
open IsaWitness.Release
open IsaWitness.Release.Export.UserAccess
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.ModelIface.Step.S3CallSub IsaWitness.Release.Export.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining

theorem checkedFpImm_actual : CheckedAccess formsFpImm := checkedFpImm trapProjection

theorem checkedFpIntegral_actual : CheckedAccess formsFpIntegral := by
  letI := fpEntry
  exact checkedFpIntegral trapProjection

theorem checkedFpSimdIntegral_actual : CheckedAccess formsFpSimdIntegral := by
  letI := fpEntry
  exact checkedFpSimdIntegral trapProjection

theorem checkedFpCompareSign_actual : CheckedAccess formsFpCompareSign := by
  letI := fpEntry
  exact checkedFpCompareSign trapProjection

theorem checkedFpWidth_actual : CheckedAccess formsFpWidth := by
  letI := fpEntry
  exact checkedFpWidth trapProjection

theorem checkedSimdScaled_actual : CheckedAccess formsSimdScaled := by
  letI := fpEntry
  exact checkedSimdScaled trapProjection

end CertiFFI.Card.Execution.Release.Export.Access
