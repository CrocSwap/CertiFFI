/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

/-! Equality of walk state beyond the public register set. -/
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The 64-bit walk-read system registers outside `cyclePubE`. -/
def walkNonPub64 : Bank_BitVec_64 → Bool
  | .VTCR_EL2 | .VTTBR
  | .MPAM0_EL1 | ._MPAM1_EL1 | .MPAM2_EL2 | ._MPAM3_EL3 | .MPAMHCR_EL2 | .MPAMIDR_EL1
  | .MPAMSM_EL1 | .MPAMVPM0_EL2 | .MPAMVPM1_EL2 | .MPAMVPM2_EL2 | .MPAMVPM3_EL2
  | .MPAMVPM4_EL2 | .MPAMVPM5_EL2 | .MPAMVPM6_EL2 | .MPAMVPM7_EL2 | .MPAMVPMV_EL2
  | .MECID_P0_EL2 | .MECID_P1_EL2 | .VMECID_P_EL2
  | .MECID_A0_EL2 | .MECID_A1_EL2 | .VMECID_A_EL2 | .MECID_RL_A_EL3
  | .MAIR2_EL3 | .PIR_EL3 | .SCTLR2_EL3 | .POR_EL0 | .POR_EL1 | .POR_EL2 | .POR_EL3
  | .MDCCSR_EL0 | .OSLSR_EL1 | .OSDLR_EL1 | .MDCR_EL3 | ._SDER32_EL3 | .SDER32_EL2
  | .DBGPRCR_EL1 => true
  | _ => false

/-- `ProcState` with flags and the public fields (`BTYPE`, `EL`, `IT`, `SS`, `nRW`) masked out. -/
def walkNonPubPS (p : ProcState) : ProcState :=
  { p with N := 0, Z := 0, C := 0, V := 0, BTYPE := 0, EL := 0, IT := 0, SS := 0, nRW := 0 }

/-- Agreement on the walk-read registers outside `cyclePubE` (minus `_EDSCR`, which is discharged
by `Debug.Off`). -/
structure WalkNonPubEq (r₁ r₂ : Regs) : Prop where
  b64 : ∀ reg, walkNonPub64 reg = true → r₁.bank_BitVec_64 reg = r₂.bank_BitVec_64 reg
  vttbr : r₁.bank_BitVec_128 ._VTTBR_EL2 = r₂.bank_BitVec_128 ._VTTBR_EL2
  dbgprcr : r₁.bank_BitVec_32 ._DBGPRCR = r₂.bank_BitVec_32 ._DBGPRCR
  dbgosdlr : r₁.bank_BitVec_32 ._DBGOSDLR = r₂.bank_BitVec_32 ._DBGOSDLR
  gicc : r₁.bank_BitVec_32 .GICC_CTLR = r₂.bank_BitVec_32 .GICC_CTLR
  spePend : r₁.bank_Vector_Bool_32 .SPESampleCounterPending =
    r₂.bank_Vector_Bool_32 .SPESampleCounterPending
  speVal : r₁.bank_Vector_Bool_32 .SPESampleCounterValid =
    r₂.bank_Vector_Bool_32 .SPESampleCounterValid
  gicAct : r₁.bank_Option_InterruptID .__GIC_Active = r₂.bank_Option_InterruptID .__GIC_Active
  gicPend : r₁.bank_Option_InterruptID .__GIC_Pending = r₂.bank_Option_InterruptID .__GIC_Pending
  dbgen : r₁.bank_Signal .DBGEN = r₂.bank_Signal .DBGEN
  spiden : r₁.bank_Signal .SPIDEN = r₂.bank_Signal .SPIDEN
  rlpiden : r₁.bank_Signal .RLPIDEN = r₂.bank_Signal .RLPIDEN
  rtpiden : r₁.bank_Signal .RTPIDEN = r₂.bank_Signal .RTPIDEN
  aes : r₁.bank_Bool .__apply_effective_shareability =
    r₂.bank_Bool .__apply_effective_shareability
  ps : walkNonPubPS r₁.PSTATE = walkNonPubPS r₂.PSTATE

end CertiFFI.Card.Rules.Release.TwoRun
