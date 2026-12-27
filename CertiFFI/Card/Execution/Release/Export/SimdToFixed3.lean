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

def formsSimdToFixed3 : List Form :=
  [FcvtpsHalfScalar.form, FcvtpsFullScalar.form, FcvtpsHalfVector.form, FcvtpsFullVector.form,
      FcvtpuHalfScalar.form, FcvtpuFullScalar.form, FcvtpuHalfVector.form, FcvtpuFullVector.form]

theorem checkedSimdToFixed3 [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsSimdToFixed3 := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtpsHalfScalar.data rfl FcvtpsHalfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtpsFullScalar.data rfl FcvtpsFullScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtpsHalfVector.data rfl FcvtpsHalfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtpsFullVector.data rfl FcvtpsFullVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtpuHalfScalar.data rfl FcvtpuHalfScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtpuFullScalar.data rfl FcvtpuFullScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtpuHalfVector.data rfl FcvtpuHalfVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtpuFullVector.data rfl FcvtpuFullVector.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    unfold FcvtpsHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtpsHalfScalar.valid R b g v) := by
      unfold FcvtpsHalfScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtpsHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtpsFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtpsFullScalar.valid R b g v) := by
      unfold FcvtpsFullScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtpsFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtpsHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtpsHalfVector.valid R b g v) := by
      unfold FcvtpsHalfVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtpsHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtpsFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtpsFullVector.valid R b g v) := by
      unfold FcvtpsFullVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtpsFullVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtpuHalfScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtpuHalfScalar.valid R b g v) := by
      unfold FcvtpuHalfScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtpuHalfScalar.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtpuFullScalar.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtpuFullScalar.valid R b g v) := by
      unfold FcvtpuFullScalar.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtpuFullScalar.tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW tr b AccessExit.undefined
      | apply AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtpuHalfVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtpuHalfVector.valid R b g v) := by
      unfold FcvtpuHalfVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtpuHalfVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply IsaWitness.Release.Export.Access.AccessExit.closed.test
  · intro W x R _ _ b v
    unfold FcvtpuFullVector.body
    erw [Impl.Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x (FcvtpuFullVector.valid R b g v) := by
      unfold FcvtpuFullVector.valid
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdToFixed tr
    unfold FcvtpuFullVector.tail
    repeat' first
      | split
      | apply good
      | exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
      | apply AccessExit.closed.test

end CertiFFI.Card.Execution.Release.Export.Access
