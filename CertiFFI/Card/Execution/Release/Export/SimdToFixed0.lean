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

def formsSimdToFixed0 : List Form :=
  [FcvtasHalfScalar.form, FcvtasFullScalar.form, FcvtasHalfVector.form, FcvtasFullVector.form,
      FcvtauHalfScalar.form, FcvtauFullScalar.form, FcvtauHalfVector.form, FcvtauFullVector.form]

theorem checkedSimdToFixed0 [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsSimdToFixed0 := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtasHalfScalar.data rfl FcvtasHalfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtasFullScalar.data rfl FcvtasFullScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtasHalfVector.data rfl FcvtasHalfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtasFullVector.data rfl FcvtasFullVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtauHalfScalar.data rfl FcvtauHalfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtauFullScalar.data rfl FcvtauFullScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtauHalfVector.data rfl FcvtauHalfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtauFullVector.data rfl FcvtauFullVector.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    unfold FcvtasHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtasHalfScalar.valid R b g v) := by
      unfold FcvtasHalfScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtasHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtasFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtasFullScalar.valid R b g v) := by
      unfold FcvtasFullScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtasFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtasHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtasHalfVector.valid R b g v) := by
      unfold FcvtasHalfVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtasHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtasFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtasFullVector.valid R b g v) := by
      unfold FcvtasFullVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtasFullVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtauHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtauHalfScalar.valid R b g v) := by
      unfold FcvtauHalfScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtauHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtauFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtauFullScalar.valid R b g v) := by
      unfold FcvtauFullScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtauFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtauHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtauHalfVector.valid R b g v) := by
      unfold FcvtauHalfVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtauHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtauFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtauFullVector.valid R b g v) := by
      unfold FcvtauFullVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtauFullVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply AccessExit.closed.test

end CertiFFI.Card.Execution.Release.Export.Access
