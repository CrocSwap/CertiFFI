/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SaturatingExit

open IsaWitness.Release.Export.Access (CheckedAccess TrapProjection)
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
open IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults

open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Execution.Memory.Lanes
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]




set_option maxHeartbeats 2000000

theorem checkedSaturating1 [RestoreComposeMono.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    (tr : TrapProjection) : CheckedAccess formsSaturating1 := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqsubVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqsubScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqsubVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqrshlScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqrshlVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqshlScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqshlVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SrshlScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SrshlVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SshlScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SshlVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqrshlScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqrshlVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqshlScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqshlVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UrshlScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UrshlVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UshlScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqshlImmediateScalar.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqshlImmediateVector.data rfl _ rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqshluImmediateScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  all_goals
    intro W x
    first
    | (intro b a
       first
       | refine IsaWitness.Release.Export.Access.AccessExit.closed.bumps _ (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr _ ?_)
       | refine CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr _ ?_
       | refine IsaWitness.Release.Export.Access.AccessExit.closed.test (IsaWitness.Release.Export.Access.AccessExit.closed.bumps _ (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr _ ?_))
            (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr _ IsaWitness.Release.Export.Access.AccessExit.undefined)
       | refine CertiFFI.Card.Execution.Release.Export.Access.AccessExit.ite (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.raiseSee _) (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr _ ?_))
    | intro a
    first
    | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.satGuarded tr _ _ _ _ _ _
    | exact AccessExit.featureWrap _ _ (AccessExit.satGuarded tr _ _ _ _ _) _
    | exact AccessExit.satProg tr _ _ _
end CertiFFI.Card.Execution.Release.Export.Access
