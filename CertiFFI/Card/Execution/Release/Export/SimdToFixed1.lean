/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SimdFixedExit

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

def formsSimdToFixed1 : List Form :=
  [FcvtmsHalfScalar.form, FcvtmsFullScalar.form, FcvtmsHalfVector.form, FcvtmsFullVector.form,
      FcvtmuHalfScalar.form, FcvtmuFullScalar.form, FcvtmuHalfVector.form, FcvtmuFullVector.form]

theorem checkedSimdToFixed1 [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsSimdToFixed1 := by
  refine
    CheckedAccess.realCons FcvtmsHalfScalar.data rfl FcvtmsHalfScalar.body rfl ?_ <|
    CheckedAccess.realCons FcvtmsFullScalar.data rfl FcvtmsFullScalar.body rfl ?_ <|
    CheckedAccess.realCons FcvtmsHalfVector.data rfl FcvtmsHalfVector.body rfl ?_ <|
    CheckedAccess.realCons FcvtmsFullVector.data rfl FcvtmsFullVector.body rfl ?_ <|
    CheckedAccess.realCons FcvtmuHalfScalar.data rfl FcvtmuHalfScalar.body rfl ?_ <|
    CheckedAccess.realCons FcvtmuFullScalar.data rfl FcvtmuFullScalar.body rfl ?_ <|
    CheckedAccess.realCons FcvtmuHalfVector.data rfl FcvtmuHalfVector.body rfl ?_ <|
    CheckedAccess.realCons FcvtmuFullVector.data rfl FcvtmuFullVector.body rfl ?_ <|
    CheckedAccess.nil
  · intro W x R _ _ b v
    unfold FcvtmsHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtmsHalfScalar.valid R b g v) := by
      unfold FcvtmsHalfScalar.valid
      apply AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply AccessExit.simdToFixed tr
    unfold FcvtmsHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtmsFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtmsFullScalar.valid R b g v) := by
      unfold FcvtmsFullScalar.valid
      apply AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply AccessExit.simdToFixed tr
    unfold FcvtmsFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtmsHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtmsHalfVector.valid R b g v) := by
      unfold FcvtmsHalfVector.valid
      apply AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply AccessExit.simdToFixed tr
    unfold FcvtmsHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtmsFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtmsFullVector.valid R b g v) := by
      unfold FcvtmsFullVector.valid
      apply AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply AccessExit.simdToFixed tr
    unfold FcvtmsFullVector.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtmuHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtmuHalfScalar.valid R b g v) := by
      unfold FcvtmuHalfScalar.valid
      apply AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply AccessExit.simdToFixed tr
    unfold FcvtmuHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtmuFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtmuFullScalar.valid R b g v) := by
      unfold FcvtmuFullScalar.valid
      apply AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply AccessExit.simdToFixed tr
    unfold FcvtmuFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtmuHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtmuHalfVector.valid R b g v) := by
      unfold FcvtmuHalfVector.valid
      apply AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply AccessExit.simdToFixed tr
    unfold FcvtmuHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtmuFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtmuFullVector.valid R b g v) := by
      unfold FcvtmuFullVector.valid
      apply AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply AccessExit.simdToFixed tr
    unfold FcvtmuFullVector.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test

end CertiFFI.Card.Execution.Release.Export.Access
