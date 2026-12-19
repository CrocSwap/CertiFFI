/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Base.Interface.TwoRun

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The walk-read system registers outside the public set (launch-1's `WalkRegsEq` minus
`cyclePubE`): stage 2, MPAM, MECID, EL3/POR, debug/GIC/SPE signals. -/
def walkOff64 : Bank_BitVec_64 → Bool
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

/-- The PSTATE fields the scope pins: all but the flags and the public `BTYPE`, `EL`, `IT`, `SS`,
`nRW` (masked to zero). -/
def pinPS (p : ProcState) : ProcState :=
  { p with N := 0, Z := 0, C := 0, V := 0, BTYPE := 0, EL := 0, IT := 0, SS := 0, nRW := 0 }

/-- **The walk baseline** (HIGH-B option A): the walk-read registers outside the public set equal
a card-level baseline `r0` (the claim is for every `r0`). With the public set this makes every
related pair agree on all the registers the EL0 walk reads (`WalkRegsEq`), so no pair premise is
needed. The card's EL0 steps write none of them. -/
def WalkBase (r0 : Regs) (s : State) : Prop :=
  (∀ reg, walkOff64 reg = true → s.regs.bank_BitVec_64 reg = r0.bank_BitVec_64 reg) ∧
  s.regs.bank_BitVec_128 ._VTTBR_EL2 = r0.bank_BitVec_128 ._VTTBR_EL2 ∧
  s.regs.bank_BitVec_32 ._EDSCR = r0.bank_BitVec_32 ._EDSCR ∧
  s.regs.bank_BitVec_32 ._DBGPRCR = r0.bank_BitVec_32 ._DBGPRCR ∧
  s.regs.bank_BitVec_32 ._DBGOSDLR = r0.bank_BitVec_32 ._DBGOSDLR ∧
  s.regs.bank_BitVec_32 .GICC_CTLR = r0.bank_BitVec_32 .GICC_CTLR ∧
  s.regs.bank_Vector_Bool_32 .SPESampleCounterPending =
    r0.bank_Vector_Bool_32 .SPESampleCounterPending ∧
  s.regs.bank_Vector_Bool_32 .SPESampleCounterValid =
    r0.bank_Vector_Bool_32 .SPESampleCounterValid ∧
  s.regs.bank_Option_InterruptID .__GIC_Active = r0.bank_Option_InterruptID .__GIC_Active ∧
  s.regs.bank_Option_InterruptID .__GIC_Pending = r0.bank_Option_InterruptID .__GIC_Pending ∧
  s.regs.bank_Signal .DBGEN = r0.bank_Signal .DBGEN ∧
  s.regs.bank_Signal .SPIDEN = r0.bank_Signal .SPIDEN ∧
  s.regs.bank_Signal .RLPIDEN = r0.bank_Signal .RLPIDEN ∧
  s.regs.bank_Signal .RTPIDEN = r0.bank_Signal .RTPIDEN ∧
  s.regs.bank_Bool .__apply_effective_shareability =
    r0.bank_Bool .__apply_effective_shareability ∧
  pinPS s.regs.PSTATE = pinPS r0.PSTATE

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
