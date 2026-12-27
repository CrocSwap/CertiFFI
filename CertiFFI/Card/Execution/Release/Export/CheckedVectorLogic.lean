/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults

/-! # User L2 (M9) Fault order for the 20 VectorLogic forms. -/

open IsaWitness.Release.Export.Faults (CheckedFaults)
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
@[expose] public noncomputable section

def formsVectorLogic : List Form :=
  [VectorLogical.And.form,
   VectorLogical.BicReg.form,
   VectorLogical.Orn.form,
   VectorLogical.OrrReg.form,
   VectorLogical.BicImm.form,
   VectorLogical.Movi.form,
   VectorLogical.Mvni.form,
   VectorLogical.OrrImm.form,
   VectorLogical.Bif.form,
   VectorLogical.Bit.form,
   VectorLogical.Bsl.form,
   VectorLogical.Eor.form,
   VectorPermute.Ext.form,
   VectorLogical.Not.form,
   VectorPermute.Trn1.form,
   VectorPermute.Trn2.form,
   VectorPermute.Uzp1.form,
   VectorPermute.Uzp2.form,
   VectorPermute.Zip1.form,
   VectorPermute.Zip2.form]

theorem checkedVectorLogic : CheckedFaults formsVectorLogic := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.And.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.BicReg.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.Orn.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.OrrReg.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.BicImm.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.Movi.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.Mvni.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.OrrImm.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.Bif.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.Bit.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.Bsl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.Eor.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorPermute.Ext.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorLogical.Not.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorPermute.Trn1.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorPermute.Trn2.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorPermute.Uzp1.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorPermute.Uzp2.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorPermute.Zip1.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorPermute.Zip2.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    first | apply IsaWitness.Release.Export.Faults.FaultOrder.cases | apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.fieldCases
    intro x
    first
    | apply IsaWitness.Release.Export.Faults.FaultOrder.vector
    | apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded
      · apply IsaWitness.Release.Export.Faults.FaultOrder.vector
      · exact IsaWitness.Release.Export.Faults.FaultOrder.fail

end
end CertiFFI.Card.Execution.Release.Export.Faults
