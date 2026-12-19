/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults

/-! # User L2 (M9) Fault order for the 16 AddSub forms. -/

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
    CheckedFaults.of_data AddSubCarry.Adc.data rfl ?_ <|
    CheckedFaults.of_data AddSubCarry.Adcs.data rfl ?_ <|
    CheckedFaults.of_data AddSubCarry.Sbc.data rfl ?_ <|
    CheckedFaults.of_data AddSubCarry.Sbcs.data rfl ?_ <|
    CheckedFaults.of_data AddSubShift.Add.data rfl ?_ <|
    CheckedFaults.of_data AddSubShift.Adds.data rfl ?_ <|
    CheckedFaults.of_data AddSubShift.Sub.data rfl ?_ <|
    CheckedFaults.of_data AddSubShift.Subs.data rfl ?_ <|
    CheckedFaults.of_data AddSubImm.Add.data rfl ?_ <|
    CheckedFaults.of_data AddSubImm.Adds.data rfl ?_ <|
    CheckedFaults.of_data AddSubImm.Sub.data rfl ?_ <|
    CheckedFaults.of_data AddSubImm.Subs.data rfl ?_ <|
    CheckedFaults.of_data AddSubExtend.Add.data rfl ?_ <|
    CheckedFaults.of_data AddSubExtend.Adds.data rfl ?_ <|
    CheckedFaults.of_data AddSubExtend.Sub.data rfl ?_ <|
    CheckedFaults.of_data AddSubExtend.Subs.data rfl ?_ <|
    CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    first | apply FaultOrder.cases | apply FaultOrder.fieldCases
    intro x
  next =>
    simp only [AddSubCarry.execSpec, AddSubCarry.execProg]
    exact FaultOrder.closed.bumps _ FaultOrder.write
  next =>
    simp only [AddSubCarry.execSpec, AddSubCarry.execProg]
    exact FaultOrder.closed.bumps _ FaultOrder.write
  next =>
    simp only [AddSubCarry.execSpec, AddSubCarry.execProg]
    exact FaultOrder.closed.bumps _ FaultOrder.write
  next =>
    simp only [AddSubCarry.execSpec, AddSubCarry.execProg]
    exact FaultOrder.closed.bumps _ FaultOrder.write
  next =>
    simp only [AddSubShift.execSpec, AddSubShift.execProg]
    split
    · exact FaultOrder.fail
    exact FaultOrder.closed.bump (FaultOrder.closed.bump (FaultOrder.closed.bump FaultOrder.write))
  next =>
    simp only [AddSubShift.execSpec, AddSubShift.execProg]
    split
    · exact FaultOrder.fail
    exact FaultOrder.closed.bump (FaultOrder.closed.bump (FaultOrder.closed.bump FaultOrder.write))
  next =>
    simp only [AddSubShift.execSpec, AddSubShift.execProg]
    split
    · exact FaultOrder.fail
    exact FaultOrder.closed.bump (FaultOrder.closed.bump (FaultOrder.closed.bump FaultOrder.write))
  next =>
    simp only [AddSubShift.execSpec, AddSubShift.execProg]
    split
    · exact FaultOrder.fail
    exact FaultOrder.closed.bump (FaultOrder.closed.bump (FaultOrder.closed.bump FaultOrder.write))
  next =>
    simp only [AddSubImm.execSpec, AddSubImm.execProg]
    exact FaultOrder.closed.bump (FaultOrder.closed.bump (FaultOrder.closed.bump FaultOrder.write))
  next =>
    simp only [AddSubImm.execSpec, AddSubImm.execProg]
    exact FaultOrder.closed.bump (FaultOrder.closed.bump (FaultOrder.closed.bump FaultOrder.write))
  next =>
    simp only [AddSubImm.execSpec, AddSubImm.execProg]
    exact FaultOrder.closed.bump (FaultOrder.closed.bump (FaultOrder.closed.bump FaultOrder.write))
  next =>
    simp only [AddSubImm.execSpec, AddSubImm.execProg]
    exact FaultOrder.closed.bump (FaultOrder.closed.bump (FaultOrder.closed.bump FaultOrder.write))
  next =>
    simp only [AddSubExtend.execSpec, AddSubExtend.execProg]
    split
    · exact FaultOrder.fail
    exact FaultOrder.closed.bumps _ FaultOrder.write
  next =>
    simp only [AddSubExtend.execSpec, AddSubExtend.execProg]
    split
    · exact FaultOrder.fail
    exact FaultOrder.closed.bumps _ FaultOrder.write
  next =>
    simp only [AddSubExtend.execSpec, AddSubExtend.execProg]
    split
    · exact FaultOrder.fail
    exact FaultOrder.closed.bumps _ FaultOrder.write
  next =>
    simp only [AddSubExtend.execSpec, AddSubExtend.execProg]
    split
    · exact FaultOrder.fail
    exact FaultOrder.closed.bumps _ FaultOrder.write

end
end CertiFFI.Card.Execution.Release.Export.Faults
