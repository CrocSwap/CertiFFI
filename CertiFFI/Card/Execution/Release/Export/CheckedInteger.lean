/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.GuardedCases

/-! # User L2 (M9) Fault order for the 34 Integer forms. -/

open IsaWitness.Release.Export.Faults (CheckedFaults FaultOrder)
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
@[expose] public noncomputable section
private theorem branch (op : Conditional.Operation) (b : Bool) (x : Conditional.Operands) :
    FaultOrder (Conditional.branchProg op b x) :=
  ⟨Or.inr ⟨Prog.Calls.test (.setRegs .done) .done,
    Prog.Raises.test (.setRegs .done) .done⟩, fun _ => ⟨trivial, trivial⟩⟩


def formsInteger : List Form :=
  [Cssc.Abs.form,
   FlagManipulate.Axflag.form,
   Conditional.CcmnReg.form,
   Conditional.CcmpReg.form,
   Conditional.CcmnImm.form,
   Conditional.CcmpImm.form,
   FlagManipulate.Cfinv.form,
   Cssc.Cnt.form,
   Crc.Crc32.form,
   Crc.Crc32c.form,
   Conditional.Csel.form,
   Conditional.Csinc.form,
   Conditional.Csinv.form,
   Conditional.Csneg.form,
   Cssc.Ctz.form,
   Multiply.Madd.form,
   Multiply.Msub.form,
   FlagManipulate.Rmif.form,
   Divide.Sdiv.form,
   Divide.Udiv.form,
   FlagManipulate.Setf.form,
   Multiply.Smaddl.form,
   MultiplySubLong.Smsubl.form,
   Multiply.Umaddl.form,
   MultiplySubLong.Umsubl.form,
   Cssc.Smax.form,
   Cssc.Smin.form,
   Multiply.Smulh.form,
   Multiply.Umulh.form,
   SubtractPointer.Subp.form,
   SubtractPointer.Subps.form,
   Cssc.Umax.form,
   Cssc.Umin.form,
   FlagManipulate.Xaflag.form]

theorem checkedInteger : CheckedFaults formsInteger := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Cssc.Abs.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data FlagManipulate.Axflag.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Conditional.CcmnReg.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Conditional.CcmpReg.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Conditional.CcmnImm.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Conditional.CcmpImm.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data FlagManipulate.Cfinv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Cssc.Cnt.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crc.Crc32.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crc.Crc32c.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Conditional.Csel.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Conditional.Csinc.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Conditional.Csinv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Conditional.Csneg.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Cssc.Ctz.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Multiply.Madd.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Multiply.Msub.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data FlagManipulate.Rmif.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Divide.Sdiv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Divide.Udiv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data FlagManipulate.Setf.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Multiply.Smaddl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data MultiplySubLong.Smsubl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Multiply.Umaddl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data MultiplySubLong.Umsubl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Cssc.Smax.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Cssc.Smin.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Multiply.Smulh.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Multiply.Umulh.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data SubtractPointer.Subp.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data SubtractPointer.Subps.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Cssc.Umax.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Cssc.Umin.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data FlagManipulate.Xaflag.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    first
    | apply IsaWitness.Release.Export.Faults.FaultOrder.cases
    | apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.fieldCases
    | apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.realBtiCases; intro real inst
    intro x
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write) IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test IsaWitness.Release.Export.Faults.FaultOrder.write IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ (IsaWitness.Release.Export.Faults.FaultOrder.closed.test (branch _ _ _) (branch _ _ _))
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ (IsaWitness.Release.Export.Faults.FaultOrder.closed.test (branch _ _ _) (branch _ _ _))
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ (IsaWitness.Release.Export.Faults.FaultOrder.closed.test (branch _ _ _) (branch _ _ _))
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ (IsaWitness.Release.Export.Faults.FaultOrder.closed.test (branch _ _ _) (branch _ _ _))
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test IsaWitness.Release.Export.Faults.FaultOrder.write IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write) IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    simp only [Crc.execSpec, Crc.execProg, Crc.resultProg]
    refine IsaWitness.Release.Export.Faults.FaultOrder.closed.test ?_ IsaWitness.Release.Export.Faults.FaultOrder.fail
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    simp only [Crc.execSpec, Crc.execProg, Crc.resultProg]
    refine IsaWitness.Release.Export.Faults.FaultOrder.closed.test ?_ IsaWitness.Release.Export.Faults.FaultOrder.fail
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ (IsaWitness.Release.Export.Faults.FaultOrder.closed.test (branch _ _ _) (branch _ _ _))
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ (IsaWitness.Release.Export.Faults.FaultOrder.closed.test (branch _ _ _) (branch _ _ _))
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ (IsaWitness.Release.Export.Faults.FaultOrder.closed.test (branch _ _ _) (branch _ _ _))
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ (IsaWitness.Release.Export.Faults.FaultOrder.closed.test (branch _ _ _) (branch _ _ _))
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write) IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test IsaWitness.Release.Export.Faults.FaultOrder.write IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test IsaWitness.Release.Export.Faults.FaultOrder.write IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write) IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write) IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write) IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write) IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write) IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write) IsaWitness.Release.Export.Faults.FaultOrder.fail
  next =>
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test IsaWitness.Release.Export.Faults.FaultOrder.write IsaWitness.Release.Export.Faults.FaultOrder.fail

end
end CertiFFI.Card.Execution.Release.Export.Faults
