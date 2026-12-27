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

def formsSimdToFixed4 : List Form :=
  [FcvtzsHalfScalar.form, FcvtzsFullScalar.form, FcvtzsHalfVector.form, FcvtzsFullVector.form,
      FcvtzuHalfScalar.form, FcvtzuFullScalar.form, FcvtzuHalfVector.form, FcvtzuFullVector.form]

theorem checkedSimdToFixed4 [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsSimdToFixed4 := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtzsHalfScalar.data rfl FcvtzsHalfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtzsFullScalar.data rfl FcvtzsFullScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtzsHalfVector.data rfl FcvtzsHalfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtzsFullVector.data rfl FcvtzsFullVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtzuHalfScalar.data rfl FcvtzuHalfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtzuFullScalar.data rfl FcvtzuFullScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtzuHalfVector.data rfl FcvtzuHalfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtzuFullVector.data rfl FcvtzuFullVector.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    unfold FcvtzsHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtzsHalfScalar.valid R b g v) := by
      unfold FcvtzsHalfScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtzsHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtzsFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtzsFullScalar.valid R b g v) := by
      unfold FcvtzsFullScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtzsFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtzsHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtzsHalfVector.valid R b g v) := by
      unfold FcvtzsHalfVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtzsHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtzsFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtzsFullVector.valid R b g v) := by
      unfold FcvtzsFullVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtzsFullVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtzuHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtzuHalfScalar.valid R b g v) := by
      unfold FcvtzuHalfScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtzuHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtzuFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtzuFullScalar.valid R b g v) := by
      unfold FcvtzuFullScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtzuFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtzuHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtzuHalfVector.valid R b g v) := by
      unfold FcvtzuHalfVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtzuHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtzuFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtzuFullVector.valid R b g v) := by
      unfold FcvtzuFullVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtzuFullVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply AccessExit.closed.test

end CertiFFI.Card.Execution.Release.Export.Access
