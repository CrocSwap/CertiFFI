/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

open IsaWitness.Release.Export.Faults (CheckedFaults FaultOrder)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

theorem FaultOrder.gpr (sites : List Nat) (d : BitVec 5) (v : Regs → BitVec 64) :
    FaultOrder (Impl.GprResult.prog sites d v) :=
  IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ IsaWitness.Release.Export.Faults.FaultOrder.write

theorem FaultOrder.moveProg (lane : Nat) (d : BitVec 5) (v : Regs → BitVec 64) :
    FaultOrder (Forms.VectorTransfer.moveProg lane d v) := by
  unfold Forms.VectorTransfer.moveProg
  exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded (IsaWitness.Release.Export.Faults.FaultOrder.fpen (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.gpr _ _ _)) (IsaWitness.Release.Export.Faults.FaultOrder.adv
      (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.gpr _ _ _))

def formsTransferFaults : List Form :=
  [VectorTransfer.DupGeneral.form, VectorTransfer.InsVector.form, VectorTransfer.DupScalar.form,
      VectorTransfer.Umov.form, VectorTransfer.InsGeneral.form, VectorTransfer.Tbl.form,
      VectorTransfer.DupVector.form, VectorTransfer.Smov.form, VectorTransfer.Tbx.form]

theorem checkedTransferFaults : CheckedFaults formsTransferFaults := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorTransfer.DupGeneral.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorTransfer.InsVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorTransfer.DupScalar.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorTransfer.Umov.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorTransfer.InsGeneral.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorTransfer.Tbl.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorTransfer.DupVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorTransfer.Smov.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorTransfer.Tbx.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    apply IsaWitness.Release.Export.Faults.FaultOrder.cases
    intro a
    first
    | apply IsaWitness.Release.Export.Faults.FaultOrder.vector
    | exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded (IsaWitness.Release.Export.Faults.FaultOrder.vector _ _ _) IsaWitness.Release.Export.Faults.FaultOrder.fail
    | exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.moveProg _ _ _) IsaWitness.Release.Export.Faults.FaultOrder.fail

end CertiFFI.Card.Execution.Release.Export.Faults
