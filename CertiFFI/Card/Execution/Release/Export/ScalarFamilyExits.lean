/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.GuardActual
public import IsaWitness.Release.Export.CheckedFpScalar
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3Undef

public noncomputable section
open IsaWitness.Release.Export.Access (checkedFpCompareSign_actual)
open IsaWitness.Release.Export.Access (checkedFpNegPrecision fpEntry trapProjection)
open IsaWitness.Release.Export.Access (CheckedAccess FpEntry)
open IsaWitness.Release
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : FpEntry := fpEntry

private theorem splitFamilies {a b : List Form} (h : CheckedAccess (a ++ b)) :
    CheckedAccess a ∧ CheckedAccess b :=
  ⟨fun f hf => h f (List.mem_append.mpr (.inl hf)),
   fun f hf => h f (List.mem_append.mpr (.inr hf))⟩

private theorem compareSign :
    CheckedAccess [Fcmp.form, Fcmpe.form, Fccmp.form, Fccmpe.form] ∧
    CheckedAccess [Fabs.form, Fneg.form, MinMax.Fmin.form, MinMax.Fmax.form,
      MinMax.Fminnm.form, MinMax.Fmaxnm.form] :=
  splitFamilies checkedFpCompareSign_actual

theorem compareExit :
    CheckedAccess [Fcmp.form, Fcmpe.form, Fccmp.form, Fccmpe.form] :=
  compareSign.1

theorem minMaxExit :
    CheckedAccess [Fabs.form, Fneg.form, MinMax.Fmin.form, MinMax.Fmax.form,
      MinMax.Fminnm.form, MinMax.Fmaxnm.form] :=
  compareSign.2

open IsaWitness.Forms.Impl.Forms.ScalarFP.NegatedArithmetic

private theorem negPrecision :
    CheckedAccess [Fmsub.form, Fnmadd.form, Fnmsub.form, Fnmul.form] ∧
    CheckedAccess [Fcvt.form] :=
  splitFamilies (checkedFpNegPrecision trapProjection)

theorem precisionExit : CheckedAccess [Fcvt.form] := negPrecision.2

theorem negatedExit :
    CheckedAccess [Fmsub.form, Fnmadd.form, Fnmsub.form, Fnmul.form] :=
  negPrecision.1

end CertiFFI.Card.Execution.Release.Export.Access
