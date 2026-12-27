/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

open IsaWitness.Release.Export.Faults (CheckedFaults)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

def formsVectorPairs : List Form :=
  [VectorArithmetic.Uadalp.form, VectorArithmetic.Uaddlv.form, VectorArithmetic.SmlalVector.form,
      VectorArithmetic.SmlslVector.form, VectorArithmetic.UmlalVector.form,
      VectorArithmetic.UmlslVector.form, VectorArithmetic.Saddl.form, VectorArithmetic.Uaddw.form,
      VectorArithmetic.Ssubl.form, VectorArithmetic.Uaddl.form, VectorArithmetic.Usubl.form,
      VectorArithmetic.Saddw.form, VectorArithmetic.Ssubw.form, VectorArithmetic.Usubw.form,
      VectorArithmetic.Cmhs.form, VectorArithmetic.SabaVector.form,
      VectorArithmetic.SabdVector.form, VectorArithmetic.UabaVector.form,
      VectorArithmetic.UabdVector.form, VectorArithmetic.SmullVector.form,
      VectorArithmetic.UmullVector.form, VectorArithmetic.Sminv.form, VectorArithmetic.Umaxp.form,
      VectorArithmetic.CmeqZero.form, VectorArithmetic.AddpScalar.form,
      VectorArithmetic.Shll.form, VectorArithmetic.ShaddVector.form,
      VectorArithmetic.UhaddVector.form, VectorArithmetic.ShsubVector.form,
      VectorArithmetic.UhsubVector.form, VectorArithmetic.SrhaddVector.form,
      VectorArithmetic.UrhaddVector.form, VectorArithmetic.SmaxVector.form,
      VectorArithmetic.SminVector.form, VectorArithmetic.UmaxVector.form,
      VectorArithmetic.UminVector.form, VectorArithmetic.Xtn.form, VectorArithmetic.Sshll.form,
      VectorArithmetic.Uaddlp.form, VectorArithmetic.AddpVector.form,
      VectorArithmetic.MulVector.form, VectorArithmetic.PmulVector.form,
      VectorArithmetic.Saddlp.form, VectorArithmetic.Ushl.form, VectorArithmetic.Smaxv.form,
      VectorArithmetic.Uminv.form, VectorArithmetic.Saddlv.form, VectorArithmetic.Uminp.form,
      VectorArithmetic.Addv.form, VectorArithmetic.Cmhi.form, VectorArithmetic.Smaxp.form,
      VectorArithmetic.SabalVector.form, VectorArithmetic.SabdlVector.form,
      VectorArithmetic.UabalVector.form, VectorArithmetic.UabdlVector.form,
      VectorArithmetic.CmeqReg.form, VectorArithmetic.Sminp.form, VectorArithmetic.Sadalp.form,
      VectorArithmetic.Umaxv.form, VectorArithmetic.CmltZero.form, VectorArithmetic.Addhn.form,
      VectorArithmetic.Raddhn.form, VectorArithmetic.Rsubhn.form, VectorArithmetic.Subhn.form,
      VectorArithmetic.Ushll.form, VectorArithmetic.ShlVector.form,
      VectorArithmetic.CmgeZero.form, VectorArithmetic.MlaVector.form,
      VectorArithmetic.MlsVector.form, VectorArithmetic.Shrn.form]

theorem checkedVectorPairs : CheckedFaults formsVectorPairs := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Uadalp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Uaddlv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SmlalVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SmlslVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UmlalVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UmlslVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Saddl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Uaddw.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Ssubl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Uaddl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Usubl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Saddw.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Ssubw.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Usubw.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Cmhs.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SabaVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SabdVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UabaVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UabdVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SmullVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UmullVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Sminv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Umaxp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmeqZero.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.AddpScalar.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Shll.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.ShaddVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UhaddVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.ShsubVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UhsubVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SrhaddVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UrhaddVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SmaxVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SminVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UmaxVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UminVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Xtn.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Sshll.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Uaddlp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.AddpVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.MulVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.PmulVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Saddlp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Ushl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Smaxv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Uminv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Saddlv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Uminp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Addv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Cmhi.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Smaxp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SabalVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SabdlVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UabalVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UabdlVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmeqReg.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Sminp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Sadalp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Umaxv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmltZero.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Addhn.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Raddhn.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Rsubhn.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Subhn.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Ushll.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.ShlVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmgeZero.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.MlaVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.MlsVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Shrn.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    first | apply IsaWitness.Release.Export.Faults.FaultOrder.cases | apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.fieldCases
    intro x
    first
    | apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.pairSpec
    | apply FaultOrder.vector
    | exact FaultOrder.guarded (FaultOrder.vector _ _ _) FaultOrder.fail

end CertiFFI.Card.Execution.Release.Export.Faults
