/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Base.Interface.TwoRun

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The four `Mem_read` frame locations of `WalkBase`, kept from `s` to `t`. -/
def G4Kept (s t : State) : Prop :=
  t.regs.bank_BitVec_32 .GICC_CTLR = s.regs.bank_BitVec_32 .GICC_CTLR ∧
  t.regs.bank_Vector_Bool_32 .SPESampleCounterPending =
    s.regs.bank_Vector_Bool_32 .SPESampleCounterPending ∧
  t.regs.bank_Vector_Bool_32 .SPESampleCounterValid =
    s.regs.bank_Vector_Bool_32 .SPESampleCounterValid ∧
  t.regs.bank_Option_InterruptID .__GIC_Active = s.regs.bank_Option_InterruptID .__GIC_Active

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
