/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpLower
public import IsaWitness.Release.Export.UserFpOnlyCompare

/-! # User L2 (M9) FP compare, sign and min/max exits. -/

open IsaWitness.Release.Export.Access (AccessExit CheckedAccess FpEntry FpStop TrapProjection)
open IsaWitness.Release.Export.Access.AccessExit (checkFpen closed)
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

theorem FpStop.compare (sample : Option Bool) (flags : BitVec 4) :
    FpStop (Compare.finish sample flags) := by
  intro x s _ e t hr
  rw [Compare.finish, run_setRegs_l2] at hr
  cases sample with
  | none => cases hr
  | some b =>
    change (Impl.Forms.Conditional.sampleProg b).run _ = .error (.User e) t at hr
    rw [Impl.Forms.Conditional.sampleProg, run_test_l2] at hr
    split at hr <;> cases hr

variable {real : Type} [SailReal real]

theorem FpOnly.sign (neg : Bool) (fmt : Format) (op : BitVec fmt.bits) (ctrl : BitVec 64) :
    FpOnly (Sign.value real neg fmt op ctrl) := by
  unfold Sign.value
  rw [FpOnly]
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.unpackWithExceptions

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]

theorem FpStop.compareCalculate (fmt : Format) (n m : Fin 32)
    (compareZero signalAll : Bool) (sample : Option Bool) :
    FpStop (Compare.calculate (real := real) fmt n m compareZero signalAll sample) := by
  unfold Compare.calculate
  exact IsaWitness.Release.Export.Access.FpStop.peek fun a => IsaWitness.Release.Export.Access.FpStop.peek fun b => IsaWitness.Release.Export.Access.FpStop.peek fun fpcr =>
    IsaWitness.Release.Export.Access.FpOnly.lower (FpOnly.compareValue (real := real) fmt a b signalAll fpcr) (CertiFFI.Card.Execution.Release.Export.Access.FpStop.compare sample)

namespace AccessExit
variable {W : Footprint} {x : State} (tr : TrapProjection)
include tr


theorem compare (kind : Compare.Selection) (fmt : Format) (n m : Fin 32) (signalAll : Bool) :
    AccessExit W x (Compare.program (real := real) kind fmt n m signalAll) := by
  unfold Compare.program
  apply checkFpen tr
  apply of_fpStop
  cases kind with
  | uncond b => exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.compareCalculate (real := real) fmt n m b signalAll none
  | cond cond fallback =>
    exact IsaWitness.Release.Export.Access.FpStop.control.bump (IsaWitness.Release.Export.Access.FpStop.control.test
      (CertiFFI.Card.Execution.Release.Export.Access.FpStop.compareCalculate (real := real) fmt n m false signalAll (some true))
      (CertiFFI.Card.Execution.Release.Export.Access.FpStop.compare (some false) fallback))

theorem fcmp (bti : Bool) (v : Fcmp.Fields) :
    AccessExit W x (Fcmp.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fcmp.valid real bti fmt v) :=
    eodW tr bti (compare tr (real := real) _ _ _ _ _)
  have bad : AccessExit W x (Fcmp.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold Fcmp.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fcmpe (bti : Bool) (v : Fcmpe.Fields) :
    AccessExit W x (Fcmpe.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fcmpe.valid real bti fmt v) :=
    eodW tr bti (compare tr (real := real) _ _ _ _ _)
  have bad : AccessExit W x (Fcmpe.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold Fcmpe.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fccmp (bti : Bool) (v : Fccmp.Fields) :
    AccessExit W x (Fccmp.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fccmp.valid real bti fmt v) :=
    eodW tr bti (compare tr (real := real) _ _ _ _ _)
  have bad : AccessExit W x (Fccmp.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold Fccmp.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fccmpe (bti : Bool) (v : Fccmpe.Fields) :
    AccessExit W x (Fccmpe.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fccmpe.valid real bti fmt v) :=
    eodW tr bti (compare tr (real := real) _ _ _ _ _)
  have bad : AccessExit W x (Fccmpe.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold Fccmpe.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double




theorem sign (neg : Bool) (fmt : Format) (d n : Fin 32) :
    AccessExit W x (Sign.program real neg fmt d n) := by
  unfold Sign.program
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr
  intro a ctrl
  apply FpOnly.sign

theorem fabs (bti : Bool) (v : Fabs.Fields) :
    AccessExit W x (Fabs.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fabs.valid real bti fmt v) :=
    closed.bumps _ (eodW tr bti (sign tr (real := real) _ _ _ _))
  have bad : AccessExit W x (Fabs.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold Fabs.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fneg (bti : Bool) (v : Fneg.Fields) :
    AccessExit W x (Fneg.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fneg.valid real bti fmt v) :=
    closed.bumps _ (eodW tr bti (sign tr (real := real) _ _ _ _))
  have bad : AccessExit W x (Fneg.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold Fneg.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double


variable [SailReal.Laws real]

theorem minMax (fmt : Format) (minimum numeric : Bool) (d n m : Fin 32) :
    AccessExit W x (MinMax.program (real := real) fmt minimum numeric d n m) := by
  unfold MinMax.program
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr
  intro a ctrl
  apply FpOnly.minMaxValue

theorem scalarMinMax (site : Nat) (bti minimum numeric : Bool) (ftype : BitVec 2) (d n m : Fin 32) :
    AccessExit W x (MinMax.scalarProg real site bti minimum numeric ftype d n m) := by
  have good (fmt : Format) :
      AccessExit W x (MinMax.accept real site bti fmt minimum numeric d n m) :=
    closed.bump (eodW tr bti (minMax tr (real := real) fmt minimum numeric d n m))
  have bad : AccessExit W x (MinMax.reject bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold MinMax.scalarProg
  cases Format.select ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fmax (bti : Bool) (v : MinMax.Fmax.Fields) :
    AccessExit W x (MinMax.Fmax.body real bti v) := by
  rw [MinMax.Fmax.body, Impl.Case.ofLawful_prog]
  unfold MinMax.Fmax.tail
  apply scalarMinMax tr

theorem fmin (bti : Bool) (v : MinMax.Fmin.Fields) :
    AccessExit W x (MinMax.Fmin.body real bti v) := by
  rw [MinMax.Fmin.body, Impl.Case.ofLawful_prog]
  unfold MinMax.Fmin.tail
  apply scalarMinMax tr

theorem fmaxnm (bti : Bool) (v : MinMax.Fmaxnm.Fields) :
    AccessExit W x (MinMax.Fmaxnm.body real bti v) := by
  rw [MinMax.Fmaxnm.body, Impl.Case.ofLawful_prog]
  unfold MinMax.Fmaxnm.tail
  apply scalarMinMax tr

theorem fminnm (bti : Bool) (v : MinMax.Fminnm.Fields) :
    AccessExit W x (MinMax.Fminnm.body real bti v) := by
  rw [MinMax.Fminnm.body, Impl.Case.ofLawful_prog]
  unfold MinMax.Fminnm.tail
  apply scalarMinMax tr

end AccessExit

def formsFpCompareSign : List Form :=
  [Fcmp.form,
   Fcmpe.form,
   Fccmp.form,
   Fccmpe.form,
   Fabs.form,
   Fneg.form,
   MinMax.Fmin.form,
   MinMax.Fmax.form,
   MinMax.Fminnm.form,
   MinMax.Fmaxnm.form]

theorem checkedFpCompareSign [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsFpCompareSign := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcmp.data rfl Fcmp.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcmpe.data rfl Fcmpe.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fccmp.data rfl Fccmp.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fccmpe.data rfl Fccmpe.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fabs.data rfl Fabs.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fneg.data rfl Fneg.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons MinMax.Fmin.data rfl MinMax.Fmin.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons MinMax.Fmax.data rfl MinMax.Fmax.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons MinMax.Fminnm.data rfl MinMax.Fminnm.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons MinMax.Fmaxnm.data rfl MinMax.Fmaxnm.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fcmp tr b a
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fcmpe tr b a
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fccmp tr b a
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fccmpe tr b a
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fabs tr b a
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fneg tr b a
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fmin tr b a
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fmax tr b a
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fminnm tr b a
  · intro W x R _ _ b a
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fmaxnm tr b a

end CertiFFI.Card.Execution.Release.Export.Access
