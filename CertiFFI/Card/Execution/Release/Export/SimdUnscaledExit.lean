/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SimdFixedExit

open IsaWitness.Release.Export.Access (AccessExit CheckedAccess FpEntry FpStop TrapProjection)
open IsaWitness.Release.Export.Access.AccessExit (checkAdvSimd closed)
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

namespace AccessExit
variable {W : Footprint} {x : State} {real : Type} [SailReal real]

theorem unscaledFromCore (tr : TrapProjection) [SailReal.Laws real] (fmt : Format) {w : Nat}
    (g : SimdToFixed.Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) :
    AccessExit W x (SimdFromFixed.unscaledProgram (real := real) fmt g unsigned d n) := by
  unfold SimdFromFixed.unscaledProgram
  apply checkAdvSimd tr
  apply of_fpStop
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro op
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro fpcr
  have lanes (seed : BitVec 128) :
      FpStop (SimdFromFixed.laneProgram (real := real) fmt g (SimdFromFixed.zeroFraction fmt)
          unsigned fpcr op d seed) := by
    unfold SimdFromFixed.laneProgram
    apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.rangeTransfer
    · intro i acc next hnext
      unfold SimdFromFixed.stepProg SimdFromFixed.compute
      apply IsaWitness.Release.Export.Access.FpOnly.lower
      · apply FpOnly.integerToFloatAt
      · intro v; apply hnext
    · intro final; exact IsaWitness.Release.Export.Access.FpStop.writeV _ _
  have result (b : Bool) :
      FpStop (SimdFromFixed.unscaledResultProg (real := real) fmt g unsigned fpcr op d b) := by
    unfold SimdFromFixed.unscaledResultProg
    split
    · exact IsaWitness.Release.Export.Access.FpStop.peek fun seed => IsaWitness.Release.Export.Access.FpStop.control.bump (lanes seed)
    · exact IsaWitness.Release.Export.Access.FpStop.control.bump (lanes _)
  unfold SimdFromFixed.unscaledMergeProg
  intro x s hs e t hr
  split at hr
  · exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging (fun _ => fpcr) result hs hr
  · exact result false hs hr

theorem unscaledFromFixed (tr : TrapProjection) (R : Type) [SailReal R] [SailReal.Laws R]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) :
    AccessExit W x (SimdUnscaledFromFixed.converted R bti vector wide unsigned d n fmt) := by
  have bad : AccessExit W x (SimdUnscaledFromFixed.reject bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  have width (f : Format) :
      AccessExit W x (SimdUnscaledFromFixed.byFormat R bti vector wide unsigned d n f) := by
    cases vector <;> cases f <;> cases wide <;>
      first | exact bad | (apply eodW tr; apply unscaledFromCore tr)
  cases fmt
  · exact closed.test (width .half) bad
  · exact width .single
  · exact width .double

end AccessExit

def formsSimdUnscaled : List Form :=
  [SimdUnscaledFromFixed.ScvtfScalarHalf.form, SimdUnscaledFromFixed.ScvtfScalarFloat.form,
      SimdUnscaledFromFixed.ScvtfVectorHalf.form, SimdUnscaledFromFixed.ScvtfVectorFloat.form,
      SimdUnscaledFromFixed.UcvtfScalarHalf.form, SimdUnscaledFromFixed.UcvtfScalarFloat.form,
      SimdUnscaledFromFixed.UcvtfVectorHalf.form, SimdUnscaledFromFixed.UcvtfVectorFloat.form]

theorem checkedSimdUnscaled [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsSimdUnscaled := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdUnscaledFromFixed.ScvtfScalarHalf.data rfl
        SimdUnscaledFromFixed.ScvtfScalarHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdUnscaledFromFixed.ScvtfScalarFloat.data rfl
        SimdUnscaledFromFixed.ScvtfScalarFloat.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdUnscaledFromFixed.ScvtfVectorHalf.data rfl
        SimdUnscaledFromFixed.ScvtfVectorHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdUnscaledFromFixed.ScvtfVectorFloat.data rfl
        SimdUnscaledFromFixed.ScvtfVectorFloat.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdUnscaledFromFixed.UcvtfScalarHalf.data rfl
        SimdUnscaledFromFixed.UcvtfScalarHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdUnscaledFromFixed.UcvtfScalarFloat.data rfl
        SimdUnscaledFromFixed.UcvtfScalarFloat.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdUnscaledFromFixed.UcvtfVectorHalf.data rfl
        SimdUnscaledFromFixed.UcvtfVectorHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdUnscaledFromFixed.UcvtfVectorFloat.data rfl
        SimdUnscaledFromFixed.UcvtfVectorFloat.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    unfold SimdUnscaledFromFixed.ScvtfScalarHalf.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.unscaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdUnscaledFromFixed.ScvtfScalarFloat.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.unscaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdUnscaledFromFixed.ScvtfVectorHalf.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.unscaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdUnscaledFromFixed.ScvtfVectorFloat.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.unscaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdUnscaledFromFixed.UcvtfScalarHalf.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.unscaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdUnscaledFromFixed.UcvtfScalarFloat.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.unscaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdUnscaledFromFixed.UcvtfVectorHalf.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.unscaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdUnscaledFromFixed.UcvtfVectorFloat.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.unscaledFromFixed tr

end CertiFFI.Card.Execution.Release.Export.Access
