/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.CheckedGprFpBase
public import CertiFFI.Card.Execution.Release.Export.CheckedGprFpRound
public import CertiFFI.Card.Execution.Release.Export.CheckedGprFpScaled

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

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]

def formsGprFp : List Form :=
  formsGprFpBase ++ formsGprFpRound ++ formsGprFpScaled

theorem checkedGprFp [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsGprFp :=
  (((checkedGprFpBase tr).append (checkedGprFpRound tr)).append (checkedGprFpScaled tr))

end CertiFFI.Card.Execution.Release.Export.Access
