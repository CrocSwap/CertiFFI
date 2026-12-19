/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

def formsVectorShiftCompare : List Form :=
  [VectorArithmetic.CmeqZeroScalar.form, VectorArithmetic.CmgtZeroScalar.form,
      VectorArithmetic.CmgtZero.form, VectorArithmetic.CmleZeroScalar.form,
      VectorArithmetic.CmleZero.form, VectorArithmetic.CmeqRegScalar.form,
      VectorArithmetic.CmtstScalar.form, VectorArithmetic.Cmtst.form,
      VectorArithmetic.CmgeRegScalar.form, VectorArithmetic.CmgeReg.form,
      VectorArithmetic.CmgtRegScalar.form, VectorArithmetic.CmgtReg.form,
      VectorArithmetic.CmhiScalar.form, VectorArithmetic.CmhsScalar.form,
      VectorArithmetic.CmltZeroScalar.form, VectorArithmetic.ShlScalar.form,
      VectorArithmetic.SliScalar.form, VectorArithmetic.SliVector.form,
      VectorArithmetic.SriScalar.form, VectorArithmetic.SriVector.form,
      VectorArithmetic.SrshrScalar.form, VectorArithmetic.SrshrVector.form,
      VectorArithmetic.SrsraScalar.form, VectorArithmetic.SrsraVector.form,
      VectorArithmetic.SshrScalar.form, VectorArithmetic.SshrVector.form,
      VectorArithmetic.SsraScalar.form, VectorArithmetic.SsraVector.form,
      VectorArithmetic.UrshrScalar.form, VectorArithmetic.UrshrVector.form,
      VectorArithmetic.UrsraScalar.form, VectorArithmetic.UrsraVector.form,
      VectorArithmetic.UshrScalar.form, VectorArithmetic.UshrVector.form,
      VectorArithmetic.UsraScalar.form, VectorArithmetic.UsraVector.form]

theorem checkedVectorShiftCompare : CheckedFaults formsVectorShiftCompare := by
  refine
    CheckedFaults.of_data VectorArithmetic.CmeqZeroScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmgtZeroScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmgtZero.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmleZeroScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmleZero.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmeqRegScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmtstScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Cmtst.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmgeRegScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmgeReg.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmgtRegScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmgtReg.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmhiScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmhsScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmltZeroScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.ShlScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SliScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SliVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SriScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SriVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SrshrScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SrshrVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SrsraScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SrsraVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SshrScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SshrVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SsraScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SsraVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UrshrScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UrshrVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UrsraScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UrsraVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UshrScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UshrVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UsraScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UsraVector.data rfl ?_ <|
    CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    first | apply FaultOrder.cases | apply FaultOrder.fieldCases
    intro x
    first
    | apply FaultOrder.pairSpec
    | apply FaultOrder.vector
    | exact FaultOrder.guarded (FaultOrder.vector _ _ _) FaultOrder.fail

end CertiFFI.Card.Execution.Release.Export.Faults
