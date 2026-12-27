/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SimdFixedExit

open IsaWitness.Release.Export.Access (AccessExit CheckedAccess FpEntry TrapProjection)
open IsaWitness.Release.Export.Access.AccessExit (closed)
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

theorem AccessExit.seeRaise {W : Footprint} {x : State} (msg : String) :
    AccessExit W x (.raise fun _ => .Error_See msg) := by
  intro G _ t _ _ u
  exact ⟨fun e he _ _ => by cases he; rfl, fun he => by cases he⟩

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]

theorem AccessExit.scaledFromFixed (tr : TrapProjection) {W : Footprint} {x : State} (real : Type)
    [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) :
    AccessExit W x (SimdScaledFromFixed.converted real bti vector wide unsigned d n hi lo) := by
  have bad : AccessExit W x (SimdScaledFromFixed.reject bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  have width (fmt : Format) (f : SimdFromFixed.Fraction fmt) :
      AccessExit W x (SimdScaledFromFixed.byFormat real bti vector wide unsigned d n fmt f) := by
    cases vector <;> cases fmt <;> cases wide <;>
      first | exact bad | (apply eodW tr; apply simdFromFixed tr)
  unfold SimdScaledFromFixed.converted
  split
  · exact seeRaise _
  · split
    · exact bad
    · exact closed.test (width .half _) bad
    · exact width .single _
    · exact width .double _

theorem AccessExit.scaledToFixed (tr : TrapProjection) {W : Footprint} {x : State} (real : Type)
    [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) :
    AccessExit W x (SimdScaledToFixed.converted real bti vector wide unsigned d n hi lo) := by
  have bad : AccessExit W x (SimdScaledToFixed.reject bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  have width (fmt : Format) (f : SimdToFixed.Fraction fmt) :
      AccessExit W x (SimdScaledToFixed.byFormat real bti vector wide unsigned d n fmt f) := by
    cases vector <;> cases fmt <;> cases wide <;>
      first | exact bad | (apply eodW tr; apply simdToFixed tr)
  unfold SimdScaledToFixed.converted
  split
  · exact seeRaise _
  · split
    · exact bad
    · exact closed.test (width .half _) bad
    · exact width .single _
    · exact width .double _

def formsSimdScaled : List Form :=
  [SimdScaledFromFixed.ScvtfScalar.form, SimdScaledFromFixed.ScvtfVector.form,
      SimdScaledFromFixed.UcvtfScalar.form, SimdScaledFromFixed.UcvtfVector.form,
      SimdScaledToFixed.FcvtzsScalar.form, SimdScaledToFixed.FcvtzsVector.form,
      SimdScaledToFixed.FcvtzuScalar.form, SimdScaledToFixed.FcvtzuVector.form]

theorem checkedSimdScaled [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsSimdScaled := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdScaledFromFixed.ScvtfScalar.data rfl
        SimdScaledFromFixed.ScvtfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdScaledFromFixed.ScvtfVector.data rfl
        SimdScaledFromFixed.ScvtfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdScaledFromFixed.UcvtfScalar.data rfl
        SimdScaledFromFixed.UcvtfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdScaledFromFixed.UcvtfVector.data rfl
        SimdScaledFromFixed.UcvtfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdScaledToFixed.FcvtzsScalar.data rfl
        SimdScaledToFixed.FcvtzsScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdScaledToFixed.FcvtzsVector.data rfl
        SimdScaledToFixed.FcvtzsVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdScaledToFixed.FcvtzuScalar.data rfl
        SimdScaledToFixed.FcvtzuScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdScaledToFixed.FcvtzuVector.data rfl
        SimdScaledToFixed.FcvtzuVector.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    unfold SimdScaledFromFixed.ScvtfScalar.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdScaledFromFixed.ScvtfVector.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdScaledFromFixed.UcvtfScalar.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdScaledFromFixed.UcvtfVector.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scaledFromFixed tr
  · intro W x R _ _ b v
    unfold SimdScaledToFixed.FcvtzsScalar.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scaledToFixed tr
  · intro W x R _ _ b v
    unfold SimdScaledToFixed.FcvtzsVector.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scaledToFixed tr
  · intro W x R _ _ b v
    unfold SimdScaledToFixed.FcvtzuScalar.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scaledToFixed tr
  · intro W x R _ _ b v
    unfold SimdScaledToFixed.FcvtzuVector.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scaledToFixed tr

end CertiFFI.Card.Execution.Release.Export.Access
