/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CheckedFaultFamilies
public import IsaWitness.Release.Export.CheckedVectorArith
public import IsaWitness.Release.Export.CheckedVectorEod
public import IsaWitness.Release.Export.CheckedVectorIndexed
public import IsaWitness.Release.Export.CheckedVectorLogic
public import IsaWitness.Release.Export.CheckedVectorLoops
public import IsaWitness.Release.Export.CheckedVectorPairs
public import IsaWitness.Release.Export.CheckedVectorShiftCompare
public import IsaWitness.Release.Export.CryptoFaultOrder
public import IsaWitness.Release.Export.TransferFaultOrder

open IsaWitness.Release.Export.Faults (formsFaultFamilies)
open IsaWitness.Release.Export.Faults (CheckedFaults)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

theorem formsFaultFamilies_length : formsFaultFamilies.length = 205 := by rfl

end CertiFFI.Card.Execution.Release.Export.Faults
