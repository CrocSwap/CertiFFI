/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.GuardedCases

/-! # User L2 (M9) Fault order for the 31 Logic forms. -/

open IsaWitness.Release.Export.Faults (CheckedFaults)
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
@[expose] public noncomputable section

def formsLogic : List Form :=
  [AddressRelative.Adr.form,
   AddressRelative.Adrp.form,
   LogicalImm.And.form,
   LogicalImm.Ands.form,
   LogicalImm.Eor.form,
   LogicalImm.Orr.form,
   LogicalShift.And.form,
   LogicalShift.Ands.form,
   LogicalShift.Bic.form,
   LogicalShift.Bics.form,
   LogicalShift.Eon.form,
   LogicalShift.Eor.form,
   LogicalShift.Orn.form,
   LogicalShift.Orr.form,
   VariableShift.Asrv.form,
   VariableShift.Lslv.form,
   VariableShift.Lsrv.form,
   VariableShift.Rorv.form,
   Bitfield.Bfm.form,
   Bitfield.Sbfm.form,
   Bitfield.Ubfm.form,
   LeadingCount.Cls.form,
   LeadingCount.Clz.form,
   Extract.Extr.form,
   MoveWide.Movk.form,
   MoveWide.Movn.form,
   MoveWide.Movz.form,
   Reversal.Rbit.form,
   Reversal.Rev.form,
   Reversal.Rev16.form,
   Reversal.Rev32.form]

theorem checkedLogic : CheckedFaults formsLogic := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddressRelative.Adr.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data AddressRelative.Adrp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalImm.And.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalImm.Ands.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalImm.Eor.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalImm.Orr.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalShift.And.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalShift.Ands.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalShift.Bic.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalShift.Bics.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalShift.Eon.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalShift.Eor.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalShift.Orn.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LogicalShift.Orr.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VariableShift.Asrv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VariableShift.Lslv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VariableShift.Lsrv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VariableShift.Rorv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Bitfield.Bfm.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Bitfield.Sbfm.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Bitfield.Ubfm.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LeadingCount.Cls.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data LeadingCount.Clz.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Extract.Extr.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data MoveWide.Movk.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data MoveWide.Movn.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data MoveWide.Movz.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Reversal.Rbit.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Reversal.Rev.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Reversal.Rev16.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Reversal.Rev32.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    first
    | apply IsaWitness.Release.Export.Faults.FaultOrder.cases
    | apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.fieldCases
    | apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guardedCases
    intro x
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalImm.execSpec, LogicalImm.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalImm.execSpec, LogicalImm.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalImm.execSpec, LogicalImm.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalImm.execSpec, LogicalImm.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalShift.execSpec, LogicalShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalShift.execSpec, LogicalShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalShift.execSpec, LogicalShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalShift.execSpec, LogicalShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalShift.execSpec, LogicalShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalShift.execSpec, LogicalShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalShift.execSpec, LogicalShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [LogicalShift.execSpec, LogicalShift.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [Bitfield.execSpec, Bitfield.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [Bitfield.execSpec, Bitfield.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [Bitfield.execSpec, Bitfield.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [Extract.execSpec, Extract.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [MoveWide.execSpec, MoveWide.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [MoveWide.execSpec, MoveWide.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [MoveWide.execSpec, MoveWide.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [Reversal.Byte.execSpec, Reversal.Byte.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [Reversal.Byte.execSpec, Reversal.Byte.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [Reversal.Byte.execSpec, Reversal.Byte.execProg]
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write

end
end CertiFFI.Card.Execution.Release.Export.Faults
