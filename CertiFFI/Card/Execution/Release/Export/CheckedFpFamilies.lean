/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CheckedFpFamilies
public import IsaWitness.Release.Export.CheckedGprFp
public import IsaWitness.Release.Export.MoveExit
public import IsaWitness.Release.Export.IntegralExit
public import IsaWitness.Release.Export.SimdIntegralExit
public import IsaWitness.Release.Export.CheckedFpImm
public import IsaWitness.Release.Export.CheckedFpWidth
public import IsaWitness.Release.Export.SimdScaledExit
public import IsaWitness.Release.Export.SimdUnscaledExit
public import IsaWitness.Release.Export.SimdToFixed0
public import IsaWitness.Release.Export.SimdToFixed1
public import IsaWitness.Release.Export.SimdToFixed2
public import IsaWitness.Release.Export.SimdToFixed3
public import IsaWitness.Release.Export.SimdToFixed4

open IsaWitness.Release.Export.Access (formsFpFamilies)
open IsaWitness.Release.Export.Access (CheckedAccess FpEntry TrapProjection)
@[expose] public noncomputable section
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.Proof.Faults

section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]

end

theorem formsFpFamilies_length : formsFpFamilies.length = 132 := by rfl

end CertiFFI.Card.Execution.Release.Export.Access
