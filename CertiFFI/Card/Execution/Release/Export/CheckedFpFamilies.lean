/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.CheckedGprFp
public import CertiFFI.Card.Execution.Release.Export.MoveExit
public import CertiFFI.Card.Execution.Release.Export.IntegralExit
public import CertiFFI.Card.Execution.Release.Export.SimdIntegralExit
public import CertiFFI.Card.Execution.Release.Export.CheckedFpImm
public import CertiFFI.Card.Execution.Release.Export.CheckedFpWidth
public import CertiFFI.Card.Execution.Release.Export.SimdScaledExit
public import CertiFFI.Card.Execution.Release.Export.SimdUnscaledExit
public import CertiFFI.Card.Execution.Release.Export.SimdToFixed0
public import CertiFFI.Card.Execution.Release.Export.SimdToFixed1
public import CertiFFI.Card.Execution.Release.Export.SimdToFixed2
public import CertiFFI.Card.Execution.Release.Export.SimdToFixed3
public import CertiFFI.Card.Execution.Release.Export.SimdToFixed4

open IsaWitness.Release.Export.Access (CheckedAccess FpEntry TrapProjection)
@[expose] public noncomputable section
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open CertiFFI.Card.Execution.Proof.Faults

section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]

def formsSimdToFixed : List Form :=
  formsSimdToFixed0 ++ formsSimdToFixed1 ++ formsSimdToFixed2 ++ formsSimdToFixed3 ++
      formsSimdToFixed4

theorem checkedSimdToFixed [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsSimdToFixed :=
  (((((checkedSimdToFixed0 tr).append (checkedSimdToFixed1 tr)).append (checkedSimdToFixed2
      tr)).append (checkedSimdToFixed3 tr)).append (checkedSimdToFixed4 tr))

def formsFpFamilies : List Form :=
  formsFpScalar ++ formsFpWidth ++ formsFpMoves ++ formsGprFp ++ formsFpIntegral ++
      formsFpSimdIntegral ++
      CertiFFI.Card.Execution.Release.Export.Faults.formsFpImm ++ formsSimdScaled ++ formsSimdUnscaled ++ formsSimdToFixed

theorem checkedFpFamilies [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsFpFamilies :=
  ((((((((((checkedFpScalar tr).append (checkedFpWidth tr)).append (checkedFpMoves tr)).append
      (checkedGprFp tr)).append (checkedFpIntegral tr)).append (checkedFpSimdIntegral tr)).append
      (checkedFpImm tr)).append (checkedSimdScaled tr)).append (checkedSimdUnscaled tr)).append
      (checkedSimdToFixed tr))

end

theorem formsFpFamilies_length : formsFpFamilies.length = 132 := by rfl

end CertiFFI.Card.Execution.Release.Export.Access
