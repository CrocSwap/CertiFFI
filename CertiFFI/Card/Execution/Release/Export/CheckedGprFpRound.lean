/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.GprFpExit

open IsaWitness.Release.Export.Access (AccessExit CheckedAccess FpEntry TrapProjection)
open IsaWitness.Release.Export.Access.AccessExit (closed)
@[expose] public noncomputable section
open IsaWitness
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

open AccessExit

def formsGprFpRound : List Form :=
  [Fcvtms.form, Fcvtmu.form, Fcvtns.form, Fcvtnu.form, Fcvtps.form, Fcvtpu.form]

theorem checkedGprFpRound [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsGprFpRound := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtms.data rfl Fcvtms.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtmu.data rfl Fcvtmu.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtns.data rfl Fcvtns.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtnu.data rfl Fcvtnu.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtps.data rfl Fcvtps.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtpu.data rfl Fcvtpu.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    unfold Fcvtms.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToFixedForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtms.valid R b fmt v) := by
      unfold Fcvtms.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtms.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Fcvtmu.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToFixedForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtmu.valid R b fmt v) := by
      unfold Fcvtmu.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtmu.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Fcvtns.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToFixedForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtns.valid R b fmt v) := by
      unfold Fcvtns.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtns.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Fcvtnu.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToFixedForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtnu.valid R b fmt v) := by
      unfold Fcvtnu.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtnu.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Fcvtps.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToFixedForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtps.valid R b fmt v) := by
      unfold Fcvtps.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtps.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Fcvtpu.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToFixedForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtpu.valid R b fmt v) := by
      unfold Fcvtpu.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtpu.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good

end CertiFFI.Card.Execution.Release.Export.Access
