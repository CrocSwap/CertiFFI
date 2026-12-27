/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CheckedTable
public import CertiFFI.Card.Execution.Release.Export.CheckedProfileFamilies
public import CertiFFI.Card.Execution.Release.Export.CheckedFaultFamilies
public import CertiFFI.Card.Execution.Release.Export.CheckedFpFamilies
public import IsaWitness.Release.Export.IntegerCases
public import IsaWitness.Cycle.Export.UserSimdStructL5A

open IsaWitness.Release.Export.Memory.Lanes (checkedUnion residualOther)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
open IsaWitness.Cycle.Proof.User.Lanes
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Profile
open IsaWitness.Release.Export.UserAccess CertiFFI.Card.Execution.Release.Export.Access CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false

-- CORE: one linear pass computes the mask of all 786 constructor indices.

theorem residualOther_length : residualOther.length = 41 := by decide +kernel
theorem checkedUnion_length : checkedUnion.length = 705 := by decide +kernel
end CertiFFI.Card.Execution.Memory.Lanes
