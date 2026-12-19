/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults

/-! # User L2 (M9) Fault order for the 16 VectorArith forms. -/

open IsaWitness.Std IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
@[expose] public noncomputable section

def formsVectorArith : List Form :=
  [VectorArithmetic.AbsScalar.form,
   VectorArithmetic.AbsVector.form,
   VectorArithmetic.NegScalar.form,
   VectorArithmetic.NegVector.form,
   VectorArithmetic.AddScalar.form,
   VectorArithmetic.AddVector.form,
   VectorArithmetic.SubScalar.form,
   VectorArithmetic.SubVector.form,
   VectorArithmetic.Cls.form,
   VectorArithmetic.Clz.form,
   VectorArithmetic.CmgeZeroScalar.form,
   VectorArithmetic.Cnt.form,
   VectorArithmetic.Rbit.form,
   VectorArithmetic.Rev16.form,
   VectorArithmetic.Rev32.form,
   VectorArithmetic.Rev64.form]

theorem checkedVectorArith : CheckedFaults formsVectorArith := by
  refine
    CheckedFaults.of_data VectorArithmetic.AbsScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.AbsVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.NegScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.NegVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.AddScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.AddVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SubScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SubVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Cls.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Clz.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.CmgeZeroScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Cnt.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Rbit.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Rev16.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Rev32.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Rev64.data rfl ?_ <|
    CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    first | apply FaultOrder.cases | apply FaultOrder.fieldCases
    intro x
    first
    | apply FaultOrder.vector
    | apply FaultOrder.guarded
      · apply FaultOrder.vector
      · exact FaultOrder.fail

end
end CertiFFI.Card.Execution.Release.Export.Faults
