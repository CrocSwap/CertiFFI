module
public import IsaWitness.Release.Export.S3RebuildCfg
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15Base

/-! # CT0 O13a: the walk baseline's frame-clean locations

`walkLocs`: 70 of the locations `WalkBase` pins (CT0 rev 5): the 39 `walkOff64` registers,
`VTTBR_EL2`, `DBGPRCR`, `DBGOSDLR`, the `DBGEN`/`SPIDEN`/`RLPIDEN`/`RTPIDEN` signals,
`__apply_effective_shareability`, and the 23 PSTATE fields `pinPS` keeps. They are outside the
cycle's prefix/fetch/mid footprint (`walkLocs_reach`), its end footprint (`walkLocs_end`) and
`Mem_read`'s OK-path frame (`walkLocs_mem`), so a per-word census (`Cen`) keeps them.

Not here: `_EDSCR` (the prefix writes `PipeAdv`; `CycleAmbient`), and `GICC_CTLR`,
`SPESampleCounterPending/Valid`, `__GIC_Active`, `__GIC_Pending` (`Mem_read`'s OK frame). -/

@[expose] public section
namespace CertiFFI.Generic.Card.LessThanBit.CT0CenLocs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
set_option autoImplicit false

/-- The `walkOff64` registers (CT0 rev 5), as a list. -/
def walk64 : List Bank_BitVec_64 := [.VTCR_EL2, .VTTBR, .MPAM0_EL1, ._MPAM1_EL1, .MPAM2_EL2,
  ._MPAM3_EL3, .MPAMHCR_EL2, .MPAMIDR_EL1, .MPAMSM_EL1, .MPAMVPM0_EL2, .MPAMVPM1_EL2,
  .MPAMVPM2_EL2, .MPAMVPM3_EL2, .MPAMVPM4_EL2, .MPAMVPM5_EL2, .MPAMVPM6_EL2, .MPAMVPM7_EL2,
  .MPAMVPMV_EL2, .MECID_P0_EL2, .MECID_P1_EL2, .VMECID_P_EL2, .MECID_A0_EL2, .MECID_A1_EL2,
  .VMECID_A_EL2, .MECID_RL_A_EL3, .MAIR2_EL3, .PIR_EL3, .SCTLR2_EL3, .POR_EL0, .POR_EL1,
  .POR_EL2, .POR_EL3, .MDCCSR_EL0, .OSLSR_EL1, .OSDLR_EL1, .MDCR_EL3, ._SDER32_EL3,
  .SDER32_EL2, .DBGPRCR_EL1]

/-- The PSTATE fields `pinPS` keeps (all but `N Z C V BTYPE EL IT SS nRW`). -/
def walkPS : List PField := [.D, .A, .I, .F, .EXLOCK, .PAN, .UAO, .DIT, .TCO, .PM, .PPEND, .ZA,
  .SM, .ALLINT, .IL, .SP, .Q, .GE, .SSBS, .J, .T, .E, .M]

/-- The other frame-clean `WalkBase` locations. -/
def walkOther : List Loc := [.bBitVec_128 ._VTTBR_EL2, .bBitVec_32 ._DBGPRCR,
  .bBitVec_32 ._DBGOSDLR, .bSignal .DBGEN, .bSignal .SPIDEN, .bSignal .RLPIDEN,
  .bSignal .RTPIDEN, .bBool .__apply_effective_shareability]

/-- The 70 frame-clean locations of `WalkBase`. -/
def walkLocs : List Loc := walk64.map Loc.bBitVec_64 ++ walkOther ++ walkPS.map Loc.pstate

theorem walkLocs_reach : ∀ l ∈ walkLocs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp,
    x.overlaps l = false := by decide +kernel

theorem walkLocs_end : ∀ l ∈ walkLocs, ∀ x ∈ endFp, x.overlaps l = false := by decide +kernel

theorem walkLocs_mem : ∀ y ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15,
    ∀ l ∈ walkLocs, y.overlaps l = false := by decide +kernel

/-- The four `WalkBase` locations in `Mem_read`'s OK-path frame: kept by every non-LDP word
(`Cen4`); at the LDP words by btypenext's `ldp_agreeR`. -/
def g4Locs : List Loc := [.bBitVec_32 .GICC_CTLR, .bVector_Bool_32 .SPESampleCounterPending,
  .bVector_Bool_32 .SPESampleCounterValid, .bOption_InterruptID .__GIC_Active]

theorem g4Locs_reach : ∀ l ∈ g4Locs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp,
    x.overlaps l = false := by decide +kernel

theorem g4Locs_end : ∀ l ∈ g4Locs, ∀ x ∈ endFp, x.overlaps l = false := by decide +kernel

end CertiFFI.Generic.Card.LessThanBit.CT0CenLocs
