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

private theorem fromWidth (tr : TrapProjection) {W : Footprint} {x : State} (real : Type)
    [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) (d : Fin 32) (n : BitVec 5)
    (sf : BitVec 1) (scale : BitVec 6) :
    AccessExit W x (FromIntScaled.byWidth real bti fmt unsigned d n sf scale) := by
  have good (size : Convert.IntSize) (fraction : Fin size.bits) :
      AccessExit W x (FromIntScaled.accept real bti fmt unsigned d n size fraction) := by
    unfold FromIntScaled.accept
    apply eodW tr
    unfold Convert.programScaled
    apply fromInt tr
  unfold FromIntScaled.byWidth
  split
  · apply good
  split
  · apply good
  · exact eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined

private theorem toWidth (tr : TrapProjection) {W : Footprint} {x : State} (real : Type) [SailReal
    real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) (d : BitVec 5) (n : Fin 32)
    (sf : BitVec 1) (scale : BitVec 6) :
    AccessExit W x (ToIntScaled.byWidth real bti fmt unsigned d n sf scale) := by
  have good (size : Convert.IntSize) (fraction : Fin size.bits) :
      AccessExit W x (ToIntScaled.accept real bti fmt unsigned d n size fraction) := by
    unfold ToIntScaled.accept
    apply eodW tr
    unfold Forms.ScalarFP.ToInt.programScaled
    apply toIntCore tr
  unfold ToIntScaled.byWidth
  split
  · apply good
  split
  · apply good
  · exact eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined

def formsGprFpScaled : List Form :=
  [FromIntScaled.Scvtf.form, FromIntScaled.Ucvtf.form, ToIntScaled.Fcvtzs.form,
      ToIntScaled.Fcvtzu.form, Fjcvtzs.form]

theorem checkedGprFpScaled [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsGprFpScaled := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FromIntScaled.Scvtf.data rfl FromIntScaled.Scvtf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FromIntScaled.Ucvtf.data rfl FromIntScaled.Ucvtf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ToIntScaled.Fcvtzs.data rfl ToIntScaled.Fcvtzs.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ToIntScaled.Fcvtzu.data rfl ToIntScaled.Fcvtzu.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fjcvtzs.data rfl Fjcvtzs.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    unfold FromIntScaled.Scvtf.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (FromIntScaled.reject b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    unfold FromIntScaled.Scvtf.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply fromWidth tr
      | single | double => apply fromWidth tr
  · intro W x R _ _ b v
    unfold FromIntScaled.Ucvtf.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (FromIntScaled.reject b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    unfold FromIntScaled.Ucvtf.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply fromWidth tr
      | single | double => apply fromWidth tr
  · intro W x R _ _ b v
    unfold ToIntScaled.Fcvtzs.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToIntScaled.reject b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    unfold ToIntScaled.Fcvtzs.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply toWidth tr
      | single | double => apply toWidth tr
  · intro W x R _ _ b v
    unfold ToIntScaled.Fcvtzu.body
    erw [Impl.Case.ofLawful_prog]
    apply closed.bumps
    have bad : AccessExit W x (ToIntScaled.reject b) := eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    unfold ToIntScaled.Fcvtzu.tail
    cases Format.select v.ftype with
    | none => exact bad
    | some f => cases f with
      | half => apply closed.test _ bad; apply toWidth tr
      | single | double => apply toWidth tr
  · intro W x R _ _ b v
    unfold Fjcvtzs.body
    apply closed.bumps
    exact closed.test (eodW tr b (javascript (real := R) tr _ _)) (eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined)

end CertiFFI.Card.Execution.Release.Export.Access
