/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

theorem FaultOrder.gpr (sites : List Nat) (d : BitVec 5) (v : Regs → BitVec 64) :
    FaultOrder (Impl.GprResult.prog sites d v) :=
  FaultOrder.closed.bumps _ FaultOrder.write

theorem FaultOrder.moveProg (lane : Nat) (d : BitVec 5) (v : Regs → BitVec 64) :
    FaultOrder (Forms.VectorTransfer.moveProg lane d v) := by
  unfold Forms.VectorTransfer.moveProg
  exact FaultOrder.guarded (FaultOrder.fpen (FaultOrder.gpr _ _ _)) (FaultOrder.adv
      (FaultOrder.gpr _ _ _))

def formsTransferFaults : List Form :=
  [VectorTransfer.DupGeneral.form, VectorTransfer.InsVector.form, VectorTransfer.DupScalar.form,
      VectorTransfer.Umov.form, VectorTransfer.InsGeneral.form, VectorTransfer.Tbl.form,
      VectorTransfer.DupVector.form, VectorTransfer.Smov.form, VectorTransfer.Tbx.form]

theorem checkedTransferFaults : CheckedFaults formsTransferFaults := by
  refine
    CheckedFaults.of_data VectorTransfer.DupGeneral.data rfl ?_ <|
    CheckedFaults.of_data VectorTransfer.InsVector.data rfl ?_ <|
    CheckedFaults.of_data VectorTransfer.DupScalar.data rfl ?_ <|
    CheckedFaults.of_data VectorTransfer.Umov.data rfl ?_ <|
    CheckedFaults.of_data VectorTransfer.InsGeneral.data rfl ?_ <|
    CheckedFaults.of_data VectorTransfer.Tbl.data rfl ?_ <|
    CheckedFaults.of_data VectorTransfer.DupVector.data rfl ?_ <|
    CheckedFaults.of_data VectorTransfer.Smov.data rfl ?_ <|
    CheckedFaults.of_data VectorTransfer.Tbx.data rfl ?_ <|
    CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    apply FaultOrder.cases
    intro a
    first
    | apply FaultOrder.vector
    | exact FaultOrder.guarded (FaultOrder.vector _ _ _) FaultOrder.fail
    | exact FaultOrder.guarded (FaultOrder.moveProg _ _ _) FaultOrder.fail

end CertiFFI.Card.Execution.Release.Export.Faults
