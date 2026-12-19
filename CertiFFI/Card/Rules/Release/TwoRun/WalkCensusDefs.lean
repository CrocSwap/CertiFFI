/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The 64-bit walk-read system registers outside the public set. -/
@[expose] def walk64 : List Bank_BitVec_64 :=
  [.VTCR_EL2, .VTTBR, .MPAM0_EL1, ._MPAM1_EL1, .MPAM2_EL2, ._MPAM3_EL3, .MPAMHCR_EL2,
   .MPAMIDR_EL1, .MPAMSM_EL1, .MPAMVPM0_EL2, .MPAMVPM1_EL2, .MPAMVPM2_EL2, .MPAMVPM3_EL2,
   .MPAMVPM4_EL2, .MPAMVPM5_EL2, .MPAMVPM6_EL2, .MPAMVPM7_EL2, .MPAMVPMV_EL2,
   .MECID_P0_EL2, .MECID_P1_EL2, .VMECID_P_EL2, .MECID_A0_EL2, .MECID_A1_EL2, .VMECID_A_EL2,
   .MECID_RL_A_EL3, .MAIR2_EL3, .PIR_EL3, .SCTLR2_EL3, .POR_EL0, .POR_EL1, .POR_EL2, .POR_EL3,
   .MDCCSR_EL0, .OSLSR_EL1, .OSDLR_EL1, .MDCR_EL3, ._SDER32_EL3, .SDER32_EL2, .DBGPRCR_EL1]

/-- The PSTATE fields other than the flags, `BTYPE`, `EL`, `IT`, `SS` and `nRW`. -/
@[expose] def pinFields : List PField :=
  [.D, .A, .I, .F, .EXLOCK, .PAN, .UAO, .DIT, .TCO, .PM, .PPEND, .ZA, .SM, .ALLINT, .IL, .SP, .Q,
   .GE, .SSBS, .J, .T, .E, .M]

/-- The walk baseline locations kept by every card cycle's footprints: all but `EDSCR` and the
GIC / SPE-counter registers (`walkGicSpe`). -/
@[expose] def walkLocs : List Loc :=
  walk64.map .bBitVec_64 ++ pinFields.map .pstate ++
  [.bBitVec_128 ._VTTBR_EL2, .bBitVec_32 ._DBGPRCR, .bBitVec_32 ._DBGOSDLR,
   .bSignal .DBGEN, .bSignal .SPIDEN, .bSignal .RLPIDEN, .bSignal .RTPIDEN,
   .bBool .__apply_effective_shareability]

/-- The rest of the walk baseline apart from `EDSCR`: in the OK-path write set of a memory read
(`memReadOkWrites15`: a GIC CPU-interface access, SPE sampling), so a load's footprint does not
keep them; a separate piece (GIC monotonicity, SPE off). -/
@[expose] def walkGicSpe : List Loc :=
  [.bBitVec_32 .GICC_CTLR, .bVector_Bool_32 .SPESampleCounterPending,
   .bVector_Bool_32 .SPESampleCounterValid, .bOption_InterruptID .__GIC_Active,
   .bOption_InterruptID .__GIC_Pending]

end CertiFFI.Card.Rules.Release.TwoRun
