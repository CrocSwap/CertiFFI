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

def formsGprFpBase : List Form :=
  [Scvtf.form, Ucvtf.form, Fcvtzs.form, Fcvtzu.form, Fcvtas.form, Fcvtau.form]

theorem checkedGprFpBase [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsGprFpBase := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Scvtf.data rfl Scvtf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Ucvtf.data rfl Ucvtf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtzs.data rfl Fcvtzs.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtzu.data rfl Fcvtzu.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtas.data rfl Fcvtas.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtau.data rfl Fcvtau.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    unfold Scvtf.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ConvertForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Scvtf.valid R b fmt v) := by
      unfold Scvtf.valid
      apply eodW tr
      unfold Convert.program
      apply fromInt tr
    unfold Scvtf.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Ucvtf.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ConvertForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Ucvtf.valid R b fmt v) := by
      unfold Ucvtf.valid
      apply eodW tr
      unfold Convert.program
      apply fromInt tr
    unfold Ucvtf.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Fcvtzs.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToIntForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtzs.valid R b fmt v) := by
      unfold Fcvtzs.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.program Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtzs.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Fcvtzu.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToIntForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtzu.valid R b fmt v) := by
      unfold Fcvtzu.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.program Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtzu.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Fcvtas.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToFixedForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtas.valid R b fmt v) := by
      unfold Fcvtas.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtas.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good
  · intro W x R _ _ b v
    unfold Fcvtau.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToFixedForms.invalid b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    have good (fmt : Format) : AccessExit W x (Fcvtau.valid R b fmt v) := by
      unfold Fcvtau.valid
      apply eodW tr
      unfold Forms.ScalarFP.ToInt.programWithRounding
      apply toIntCore tr
    unfold Fcvtau.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply good
      | single | double => apply good

end CertiFFI.Card.Execution.Release.Export.Access
