/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.CheckedVectorArith
public import CertiFFI.Card.Execution.Release.Export.CheckedVectorEod
public import CertiFFI.Card.Execution.Release.Export.CheckedVectorIndexed
public import CertiFFI.Card.Execution.Release.Export.CheckedVectorLogic
public import CertiFFI.Card.Execution.Release.Export.CheckedVectorLoops
public import CertiFFI.Card.Execution.Release.Export.CheckedVectorPairs
public import CertiFFI.Card.Execution.Release.Export.CheckedVectorShiftCompare
public import CertiFFI.Card.Execution.Release.Export.CryptoFaultOrder
public import CertiFFI.Card.Execution.Release.Export.TransferFaultOrder

open IsaWitness.Release.Export.Faults (CheckedFaults)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

def formsFaultFamilies : List Form :=
  formsVectorArith ++ formsVectorEod ++ formsVectorIndexed ++ formsVectorLogic ++ formsVectorLoops
      ++ formsVectorPairs ++ formsVectorShiftCompare ++ formsCryptoFaults ++ formsTransferFaults

theorem checkedFaultFamilies : CheckedFaults formsFaultFamilies :=
  ((((((((checkedVectorArith.append checkedVectorEod).append checkedVectorIndexed).append
      checkedVectorLogic).append checkedVectorLoops).append checkedVectorPairs).append
      checkedVectorShiftCompare).append checkedCryptoFaults).append checkedTransferFaults)

theorem formsFaultFamilies_length : formsFaultFamilies.length = 205 := by rfl

end CertiFFI.Card.Execution.Release.Export.Faults
