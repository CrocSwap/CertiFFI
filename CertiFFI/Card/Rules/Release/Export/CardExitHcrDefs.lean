/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Export.S3Interrupt
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3Interrupt
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

@[expose] public noncomputable section

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CardExitHcr

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- QuietPend's routing half: no virtual interrupt is routable from EL0. -/
def RouteQuiet (r : Regs) : Prop :=
  _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) = 1#1 ∨
    (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) = 0#1 ∧
      _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get r) = 0#1 ∧
      _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get r) = 0#1)

end CertiFFI.Card.Rules.Release.Export.CardExitHcr
end
