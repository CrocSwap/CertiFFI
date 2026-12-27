/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults

/-! # User L2 (M9) Fault order for the 16 AddSub forms. -/

open IsaWitness.Release.Export.Faults (CheckedFaults)
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
@[expose] public noncomputable section

def formsAddSub : List Form :=
  [AddSubCarry.Adc.form,
   AddSubCarry.Adcs.form,
   AddSubCarry.Sbc.form,
   AddSubCarry.Sbcs.form,
   AddSubShift.Add.form,
   AddSubShift.Adds.form,
   AddSubShift.Sub.form,
   AddSubShift.Subs.form,
   AddSubImm.Add.form,
   AddSubImm.Adds.form,
   AddSubImm.Sub.form,
   AddSubImm.Subs.form,
   AddSubExtend.Add.form,
   AddSubExtend.Adds.form,
   AddSubExtend.Sub.form,
   AddSubExtend.Subs.form]

theorem checkedAddSub : CheckedFaults formsAddSub := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubCarry.Adc.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubCarry.Adcs.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubCarry.Sbc.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubCarry.Sbcs.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubShift.Add.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubShift.Adds.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubShift.Sub.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubShift.Subs.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubImm.Add.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubImm.Adds.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubImm.Sub.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubImm.Subs.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubExtend.Add.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubExtend.Adds.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubExtend.Sub.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddSubExtend.Subs.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    first | apply IsaWitness.Release.Export.Faults.FaultOrder.cases | apply FaultOrder.fieldCases
    intro x
  next =>
    simp only [AddSubCarry.execSpec, AddSubCarry.execProg]
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [AddSubCarry.execSpec, AddSubCarry.execProg]
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [AddSubCarry.execSpec, AddSubCarry.execProg]
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [AddSubCarry.execSpec, AddSubCarry.execProg]
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [AddSubShift.execSpec, AddSubShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write))
  next =>
    simp only [AddSubShift.execSpec, AddSubShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write))
  next =>
    simp only [AddSubShift.execSpec, AddSubShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write))
  next =>
    simp only [AddSubShift.execSpec, AddSubShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write))
  next =>
    simp only [AddSubImm.execSpec, AddSubImm.execProg]
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write))
  next =>
    simp only [AddSubImm.execSpec, AddSubImm.execProg]
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write))
  next =>
    simp only [AddSubImm.execSpec, AddSubImm.execProg]
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write))
  next =>
    simp only [AddSubImm.execSpec, AddSubImm.execProg]
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write))
  next =>
    simp only [AddSubExtend.execSpec, AddSubExtend.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [AddSubExtend.execSpec, AddSubExtend.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [AddSubExtend.execSpec, AddSubExtend.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [AddSubExtend.execSpec, AddSubExtend.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write

end
end CertiFFI.Card.Execution.Release.Export.Faults
