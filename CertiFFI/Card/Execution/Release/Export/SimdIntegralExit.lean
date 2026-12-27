/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpLower
public import IsaWitness.Release.Export.UserFpOnlyPrecision

/-! # User L2 (M9) SIMD round-to-integral FP exits. -/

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

theorem AccessExit.simdIntegralProgram {W : Footprint} {x : State}
    (tr : TrapProjection) (R : Type) [SailReal R] [SailReal.Laws R]
    {fmt : Format} {w : Nat} (g : SimdRoundIntegral.Layout fmt w) (precise : Bool)
        (mode : ToFixed.Rounding)
    (d n : Fin 32) : AccessExit W x (SimdRoundIntegral.program (real := R) g precise mode d n) := by
  unfold SimdRoundIntegral.program
  apply IsaWitness.Release.Export.Access.AccessExit.checkAdvSimd tr
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.of_fpStop
  refine IsaWitness.Release.Export.Access.FpStop.peek fun op => IsaWitness.Release.Export.Access.FpStop.choose (d := Undef.bits w) trivial fun seed =>
      IsaWitness.Release.Export.Access.FpStop.control.bump ?_
  unfold SimdRoundIntegral.loopProgram
  refine CertiFFI.Card.Execution.Release.Export.Access.FpStop.rangeTransfer _ _ _ _ (fun i a k hk => ?_) fun _ => IsaWitness.Release.Export.Access.FpStop.writeV _ _
  unfold SimdRoundIntegral.laneProgram
  exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.fpLane _ _ (fun c => FpOnly.integral (real := R) fmt mode precise _ c) fun _ => hk _

theorem AccessExit.simdIntegralNProgram {W : Footprint} {x : State}
    (tr : TrapProjection) (R : Type) [SailReal R] [SailReal.Laws R]
    {width : RoundIntegralN.Width} {w : Nat} (g : SimdRoundIntegralN.Layout width w)
        (size : RoundIntegralN.Width)
    (mode : ToFixed.Rounding) (d n : Fin 32) :
    AccessExit W x (SimdRoundIntegralN.program (real := R) g size mode d n) := by
  unfold SimdRoundIntegralN.program
  apply IsaWitness.Release.Export.Access.AccessExit.checkAdvSimd tr
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.of_fpStop
  refine IsaWitness.Release.Export.Access.FpStop.peek fun op => IsaWitness.Release.Export.Access.FpStop.choose (d := Undef.bits w) trivial fun seed =>
      IsaWitness.Release.Export.Access.FpStop.control.bump ?_
  unfold SimdRoundIntegralN.loopProgram
  refine CertiFFI.Card.Execution.Release.Export.Access.FpStop.rangeTransfer _ _ _ _ (fun i a k hk => ?_) fun _ => IsaWitness.Release.Export.Access.FpStop.writeV _ _
  unfold SimdRoundIntegralN.laneProgram
  exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.fpLane _ _ (fun c => FpOnly.integralN (real := R) width size mode _ c) fun _ => hk _

theorem AccessExit.simdIntegral {W : Footprint} {x : State}
    (tr : TrapProjection) (R : Type) [SailReal R] [SailReal.Laws R]
    (site : Nat) (bti current half : Bool) (fixed : ToFixed.Rounding) (precise :
        Bool) (sz q : BitVec 1)
    (d n : Fin 32) :
    AccessExit W x (SimdRoundIntegral.vectorProg R site bti current half fixed
        precise sz q d n) := by
  have no : AccessExit W x (SimdRoundIntegral.reject bti) := CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti
      IsaWitness.Release.Export.Access.AccessExit.undefined
  have acc : ∀ {fmt : Format} {w : Nat} (g : SimdRoundIntegral.Layout fmt w),
      AccessExit W x (SimdRoundIntegral.accept R site bti current fixed precise g d n) := by
    intro fmt w g
    unfold SimdRoundIntegral.accept
    apply IsaWitness.Release.Export.Access.AccessExit.closed.bump
    split
    · exact IsaWitness.Release.Export.Access.AccessExit.peek fun _ => CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti
        (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegralProgram tr R _ _ _ _ _)
    · exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegralProgram tr R _ _ _ _ _)
  unfold SimdRoundIntegral.vectorProg
  split
  · exact IsaWitness.Release.Export.Access.AccessExit.closed.test (acc _) no
  · split
    · exact acc _
    · split
      · exact acc _
      · exact no

theorem AccessExit.simdIntegralN {W : Footprint} {x : State}
    (tr : TrapProjection) (R : Type) [SailReal R] [SailReal.Laws R]
    (bti current : Bool) (size : RoundIntegralN.Width) (sz q : BitVec 1) (d n : Fin 32) :
    AccessExit W x (SimdRoundIntegralN.vectorProg R bti current size sz q d n) := by
  have no : AccessExit W x (SimdRoundIntegralN.reject bti) := CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti
      IsaWitness.Release.Export.Access.AccessExit.undefined
  have acc : ∀ {width : RoundIntegralN.Width} {w : Nat} (g : SimdRoundIntegralN.Layout width w),
      AccessExit W x (SimdRoundIntegralN.accept R bti current size g d n) := by
    intro width w g
    unfold SimdRoundIntegralN.accept
    split
    · exact IsaWitness.Release.Export.Access.AccessExit.peek fun _ => CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti
        (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegralNProgram tr R _ _ _ _ _)
    · exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegralNProgram tr R _ _ _ _ _)
  unfold SimdRoundIntegralN.vectorProg
  refine IsaWitness.Release.Export.Access.AccessExit.closed.test ?_ no
  split
  · exact acc _
  · split
    · exact acc _
    · exact no

def formsFpSimdIntegral : List Form :=
  [SimdRoundIntegral.FrintAHalf.form,
   SimdRoundIntegral.FrintAVector.form,
   SimdRoundIntegral.FrintIHalf.form,
   SimdRoundIntegral.FrintIVector.form,
   SimdRoundIntegral.FrintMHalf.form,
   SimdRoundIntegral.FrintMVector.form,
   SimdRoundIntegral.FrintNHalf.form,
   SimdRoundIntegral.FrintNVector.form,
   SimdRoundIntegral.FrintPHalf.form,
   SimdRoundIntegral.FrintPVector.form,
   SimdRoundIntegral.FrintXHalf.form,
   SimdRoundIntegral.FrintXVector.form,
   SimdRoundIntegral.FrintZHalf.form,
   SimdRoundIntegral.FrintZVector.form,
   SimdRoundIntegralN.Frint32x.form,
   SimdRoundIntegralN.Frint32z.form,
   SimdRoundIntegralN.Frint64x.form,
   SimdRoundIntegralN.Frint64z.form]

theorem checkedFpSimdIntegral [RestoreComposeMono.Facts]
    (tr : TrapProjection) : CheckedAccess formsFpSimdIntegral := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintAHalf.data rfl
      SimdRoundIntegral.FrintAHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintAVector.data rfl
      SimdRoundIntegral.FrintAVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintIHalf.data rfl
      SimdRoundIntegral.FrintIHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintIVector.data rfl
      SimdRoundIntegral.FrintIVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintMHalf.data rfl
      SimdRoundIntegral.FrintMHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintMVector.data rfl
      SimdRoundIntegral.FrintMVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintNHalf.data rfl
      SimdRoundIntegral.FrintNHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintNVector.data rfl
      SimdRoundIntegral.FrintNVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintPHalf.data rfl
      SimdRoundIntegral.FrintPHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintPVector.data rfl
      SimdRoundIntegral.FrintPVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintXHalf.data rfl
      SimdRoundIntegral.FrintXHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintXVector.data rfl
      SimdRoundIntegral.FrintXVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintZHalf.data rfl
      SimdRoundIntegral.FrintZHalf.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegral.FrintZVector.data rfl
      SimdRoundIntegral.FrintZVector.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegralN.Frint32x.data rfl
      SimdRoundIntegralN.Frint32x.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegralN.Frint32z.data rfl
      SimdRoundIntegralN.Frint32z.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegralN.Frint64x.data rfl
      SimdRoundIntegralN.Frint64x.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons SimdRoundIntegralN.Frint64z.data rfl
      SimdRoundIntegralN.Frint64z.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintAHalf.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintAHalf.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintAVector.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintAVector.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintIHalf.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintIHalf.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintIVector.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintIVector.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintMHalf.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintMHalf.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintMVector.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintMVector.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintNHalf.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintNHalf.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintNVector.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintNVector.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintPHalf.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintPHalf.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintPVector.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintPVector.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintXHalf.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintXHalf.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintXVector.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintXVector.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintZHalf.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintZHalf.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegral.FrintZVector.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegral.FrintZVector.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegral tr R _ _ _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegralN.Frint32x.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegralN.Frint32x.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegralN tr R _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegralN.Frint32z.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegralN.Frint32z.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegralN tr R _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegralN.Frint64x.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegralN.Frint64x.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegralN tr R _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold SimdRoundIntegralN.Frint64z.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold SimdRoundIntegralN.Frint64z.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.simdIntegralN tr R _ _ _ _ _ _ _

end CertiFFI.Card.Execution.Release.Export.Access
