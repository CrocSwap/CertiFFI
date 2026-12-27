/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpLower
public import IsaWitness.Release.Export.UserFpOnlyPrecision

/-! # User L2 (M9) round-to-integral FP exits. -/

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

theorem AccessExit.scalarIntegral {W : Footprint} {x : State}
    (tr : TrapProjection) (R : Type) [SailReal R] [SailReal.Laws R]
    (site : Nat) (bti current : Bool) (fixed : ToFixed.Rounding) (precise : Bool) (ftype : BitVec 2)
    (d n : Fin 32) :
    AccessExit W x (ScalarRoundIntegral.scalarProg R site bti current fixed precise ftype d n) := by
  have no : AccessExit W x (ScalarRoundIntegral.reject bti) := CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      bti IsaWitness.Release.Export.Access.AccessExit.undefined
  have prog : ∀ fmt mode, AccessExit W x (ScalarRoundIntegral.program (real := R)
      fmt precise mode d n) := by
    intro fmt mode
    unfold ScalarRoundIntegral.program
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr fmt d d _ fun a c => FpOnly.integral (real := R) fmt mode precise a c
  have acc : ∀ fmt, AccessExit W x (ScalarRoundIntegral.accept R site bti current
      fmt fixed precise d n) := by
    intro fmt
    unfold ScalarRoundIntegral.accept
    apply IsaWitness.Release.Export.Access.AccessExit.closed.bump
    split
    · exact IsaWitness.Release.Export.Access.AccessExit.peek fun _ => CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti (prog _ _)
    · exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti (prog _ _)
  unfold ScalarRoundIntegral.scalarProg
  cases Format.select ftype with
  | none => exact no
  | some fmt =>
    cases fmt with
    | half => exact IsaWitness.Release.Export.Access.AccessExit.closed.test (acc .half) no
    | single => exact acc .single
    | double => exact acc .double

theorem AccessExit.scalarIntegralN {W : Footprint} {x : State}
    (tr : TrapProjection) (R : Type) [SailReal R] [SailReal.Laws R]
    (bti current : Bool) (size : RoundIntegralN.Width) (ftype : BitVec 1) (d n : Fin 32) :
    AccessExit W x (ScalarRoundIntegralN.scalarProg R bti current size ftype d n) := by
  have no : AccessExit W x (ScalarRoundIntegralN.reject bti) := CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      bti IsaWitness.Release.Export.Access.AccessExit.undefined
  have prog : ∀ width mode, AccessExit W x (ScalarRoundIntegralN.program (real := R)
      width size mode d n) := by
    intro width mode
    unfold ScalarRoundIntegralN.program
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr _ d d _ fun a c => FpOnly.integralN (real := R) width size mode a c
  unfold ScalarRoundIntegralN.scalarProg ScalarRoundIntegralN.accept
  refine IsaWitness.Release.Export.Access.AccessExit.closed.test ?_ no
  split
  · exact IsaWitness.Release.Export.Access.AccessExit.peek fun _ => CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti (prog _ _)
  · exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr bti (prog _ _)

def formsFpIntegral : List Form :=
  [ScalarRoundIntegral.FrintA.form,
   ScalarRoundIntegral.FrintI.form,
   ScalarRoundIntegral.FrintM.form,
   ScalarRoundIntegral.FrintN.form,
   ScalarRoundIntegral.FrintP.form,
   ScalarRoundIntegral.FrintX.form,
   ScalarRoundIntegral.FrintZ.form,
   ScalarRoundIntegralN.Frint32x.form,
   ScalarRoundIntegralN.Frint32z.form,
   ScalarRoundIntegralN.Frint64x.form,
   ScalarRoundIntegralN.Frint64z.form]

theorem checkedFpIntegral [RestoreComposeMono.Facts]
    (tr : TrapProjection) : CheckedAccess formsFpIntegral := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegral.FrintA.data rfl
      ScalarRoundIntegral.FrintA.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegral.FrintI.data rfl
      ScalarRoundIntegral.FrintI.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegral.FrintM.data rfl
      ScalarRoundIntegral.FrintM.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegral.FrintN.data rfl
      ScalarRoundIntegral.FrintN.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegral.FrintP.data rfl
      ScalarRoundIntegral.FrintP.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegral.FrintX.data rfl
      ScalarRoundIntegral.FrintX.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegral.FrintZ.data rfl
      ScalarRoundIntegral.FrintZ.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegralN.Frint32x.data rfl
      ScalarRoundIntegralN.Frint32x.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegralN.Frint32z.data rfl
      ScalarRoundIntegralN.Frint32z.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegralN.Frint64x.data rfl
      ScalarRoundIntegralN.Frint64x.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons ScalarRoundIntegralN.Frint64z.data rfl
      ScalarRoundIntegralN.Frint64z.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b a
    unfold ScalarRoundIntegral.FrintA.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegral.FrintA.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegral tr R _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegral.FrintI.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegral.FrintI.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegral tr R _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegral.FrintM.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegral.FrintM.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegral tr R _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegral.FrintN.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegral.FrintN.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegral tr R _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegral.FrintP.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegral.FrintP.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegral tr R _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegral.FrintX.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegral.FrintX.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegral tr R _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegral.FrintZ.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegral.FrintZ.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegral tr R _ _ _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegralN.Frint32x.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegralN.Frint32x.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegralN tr R _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegralN.Frint32z.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegralN.Frint32z.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegralN tr R _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegralN.Frint64x.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegralN.Frint64x.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegralN tr R _ _ _ _ _ _
  · intro W x R _ _ b a
    unfold ScalarRoundIntegralN.Frint64z.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold ScalarRoundIntegralN.Frint64z.tail
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.scalarIntegralN tr R _ _ _ _ _ _

end CertiFFI.Card.Execution.Release.Export.Access
