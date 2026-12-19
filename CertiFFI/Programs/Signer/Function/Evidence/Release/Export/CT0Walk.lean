/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.SecKeepDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The walk-read 64-bit registers that are not public. -/
def walkNonPub64 (reg : Bank_BitVec_64) : Bool := CertiFFI.Card.Rules.Release.TwoRun.walkNonPub64 reg

/-- `PSTATE` with its public fields masked out. -/
def walkNonPubPS (p : ProcState) : ProcState := CertiFFI.Card.Rules.Release.TwoRun.walkNonPubPS p

/-- The non-public walk registers agree (the fields of `Release.TwoRun.WalkNonPubEq`, as a
conjunction). -/
abbrev WalkNonPubEq (r₁ r₂ : Regs) : Prop :=
  (∀ reg, walkNonPub64 reg = true → r₁.bank_BitVec_64 reg = r₂.bank_BitVec_64 reg) ∧
  r₁.bank_BitVec_128 ._VTTBR_EL2 = r₂.bank_BitVec_128 ._VTTBR_EL2 ∧
  r₁.bank_BitVec_32 ._DBGPRCR = r₂.bank_BitVec_32 ._DBGPRCR ∧
  r₁.bank_BitVec_32 ._DBGOSDLR = r₂.bank_BitVec_32 ._DBGOSDLR ∧
  r₁.bank_BitVec_32 .GICC_CTLR = r₂.bank_BitVec_32 .GICC_CTLR ∧
  r₁.bank_Vector_Bool_32 .SPESampleCounterPending =
    r₂.bank_Vector_Bool_32 .SPESampleCounterPending ∧
  r₁.bank_Vector_Bool_32 .SPESampleCounterValid =
    r₂.bank_Vector_Bool_32 .SPESampleCounterValid ∧
  r₁.bank_Option_InterruptID .__GIC_Active = r₂.bank_Option_InterruptID .__GIC_Active ∧
  r₁.bank_Option_InterruptID .__GIC_Pending = r₂.bank_Option_InterruptID .__GIC_Pending ∧
  r₁.bank_Signal .DBGEN = r₂.bank_Signal .DBGEN ∧
  r₁.bank_Signal .SPIDEN = r₂.bank_Signal .SPIDEN ∧
  r₁.bank_Signal .RLPIDEN = r₂.bank_Signal .RLPIDEN ∧
  r₁.bank_Signal .RTPIDEN = r₂.bank_Signal .RTPIDEN ∧
  r₁.bank_Bool .__apply_effective_shareability =
    r₂.bank_Bool .__apply_effective_shareability ∧
  walkNonPubPS r₁.PSTATE = walkNonPubPS r₂.PSTATE

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
