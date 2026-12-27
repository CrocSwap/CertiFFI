/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SimdFixedExit

open IsaWitness.Release.Export.Access (AccessExit CheckedAccess FpEntry TrapProjection)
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

def formsSimdToFixed2 : List Form :=
  [FcvtnsHalfScalar.form, FcvtnsFullScalar.form, FcvtnsHalfVector.form, FcvtnsFullVector.form,
      FcvtnuHalfScalar.form, FcvtnuFullScalar.form, FcvtnuHalfVector.form, FcvtnuFullVector.form]

theorem checkedSimdToFixed2 [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsSimdToFixed2 := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtnsHalfScalar.data rfl FcvtnsHalfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtnsFullScalar.data rfl FcvtnsFullScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtnsHalfVector.data rfl FcvtnsHalfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtnsFullVector.data rfl FcvtnsFullVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtnuHalfScalar.data rfl FcvtnuHalfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtnuFullScalar.data rfl FcvtnuFullScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtnuHalfVector.data rfl FcvtnuHalfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtnuFullVector.data rfl FcvtnuFullVector.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    unfold FcvtnsHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtnsHalfScalar.valid R b g v) := by
      unfold FcvtnsHalfScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtnsHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtnsFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtnsFullScalar.valid R b g v) := by
      unfold FcvtnsFullScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtnsFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtnsHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtnsHalfVector.valid R b g v) := by
      unfold FcvtnsHalfVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtnsHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtnsFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtnsFullVector.valid R b g v) := by
      unfold FcvtnsFullVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtnsFullVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtnuHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtnuHalfScalar.valid R b g v) := by
      unfold FcvtnuHalfScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtnuHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtnuFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtnuFullScalar.valid R b g v) := by
      unfold FcvtnuFullScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtnuFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtnuHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtnuHalfVector.valid R b g v) := by
      unfold FcvtnuHalfVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtnuHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtnuFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtnuFullVector.valid R b g v) := by
      unfold FcvtnuFullVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtnuFullVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply AccessExit.closed.test

end CertiFFI.Card.Execution.Release.Export.Access
