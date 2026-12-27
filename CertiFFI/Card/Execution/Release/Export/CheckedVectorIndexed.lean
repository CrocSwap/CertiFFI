/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

open IsaWitness.Release.Export.Faults (CheckedFaults FaultOrder)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

open VectorArithmetic

def formsVectorIndexed : List Form :=
  [VectorArithmetic.SmullElement.form, VectorArithmetic.UmullElement.form,
      VectorArithmetic.SmlalElement.form, VectorArithmetic.SmlslElement.form,
      VectorArithmetic.UmlalElement.form, VectorArithmetic.UmlslElement.form,
      VectorArithmetic.MulElement.form, VectorArithmetic.MlaElement.form,
      VectorArithmetic.MlsElement.form]

theorem checkedVectorIndexed : CheckedFaults formsVectorIndexed := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SmullElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UmullElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SmlalElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SmlslElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UmlalElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UmlslElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.MulElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.MlaElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.MlsElement.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        change FaultOrder (SmullElement.exec.prog x)
        simp only [SmullElement.exec, IndexedMultiplyLongForms.execFor]
        split
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.vector⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        change FaultOrder (UmullElement.exec.prog x)
        simp only [UmullElement.exec, IndexedMultiplyLongForms.execFor]
        split
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.vector⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        change FaultOrder (SmlalElement.exec.prog x)
        simp only [SmlalElement.exec, IndexedMultiplyLongForms.execFor]
        split
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.vector⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        change FaultOrder (SmlslElement.exec.prog x)
        simp only [SmlslElement.exec, IndexedMultiplyLongForms.execFor]
        split
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.vector⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        change FaultOrder (UmlalElement.exec.prog x)
        simp only [UmlalElement.exec, IndexedMultiplyLongForms.execFor]
        split
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.vector⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        change FaultOrder (UmlslElement.exec.prog x)
        simp only [UmlslElement.exec, IndexedMultiplyLongForms.execFor]
        split
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.vector⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        change FaultOrder (MulElement.exec.prog x)
        simp only [MulElement.exec, IndexedMultiplyForms.execFor]
        split
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.vector⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        change FaultOrder (MlaElement.exec.prog x)
        simp only [MlaElement.exec, IndexedMultiplyAccumulateForms.execFor]
        split
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.vector⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        change FaultOrder (MlsElement.exec.prog x)
        simp only [MlsElement.exec, IndexedMultiplyAccumulateForms.execFor]
        split
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.vector⟩

end CertiFFI.Card.Execution.Release.Export.Faults
