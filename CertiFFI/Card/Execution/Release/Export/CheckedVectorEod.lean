/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

def formsVectorEod : List Form :=
  [VectorArithmetic.Smmla.form, VectorArithmetic.Ummla.form, VectorArithmetic.Usmmla.form,
      VectorArithmetic.Rshrn.form, VectorArithmetic.SudotElement.form,
      VectorArithmetic.UsdotElement.form, VectorArithmetic.UsdotVector.form]

theorem checkedVectorEod : CheckedFaults formsVectorEod := by
  refine
    CheckedFaults.of_data VectorArithmetic.Smmla.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Ummla.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Usmmla.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Rshrn.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SudotElement.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UsdotElement.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UsdotVector.data rfl ?_ <|
    CheckedFaults.nil
  · exact ⟨by decide +kernel, by
        apply FaultOrder.eodCases
        intro b x
        apply FaultOrder.closed.test
        · apply FaultOrder.closed.bumps
          apply FaultOrder.eodW
          apply FaultOrder.pairSpec
        · exact FaultOrder.eodW b FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.eodCases
        intro b x
        apply FaultOrder.closed.test
        · apply FaultOrder.closed.bumps
          apply FaultOrder.eodW
          apply FaultOrder.pairSpec
        · exact FaultOrder.eodW b FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.eodCases
        intro b x
        apply FaultOrder.closed.test
        · apply FaultOrder.closed.bumps
          apply FaultOrder.eodW
          apply FaultOrder.pairSpec
        · exact FaultOrder.eodW b FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.eodCases
        intro b x
        apply FaultOrder.guarded
        · exact FaultOrder.fail
        · apply FaultOrder.eodW
          apply FaultOrder.pairSpec⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.cases
        intro x
        apply FaultOrder.closed.test
        · apply FaultOrder.pairSpec
        · exact FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.cases
        intro x
        apply FaultOrder.closed.test
        · apply FaultOrder.pairSpec
        · exact FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.cases
        intro x
        apply FaultOrder.closed.test
        · apply FaultOrder.pairSpec
        · exact FaultOrder.fail⟩

end CertiFFI.Card.Execution.Release.Export.Faults
