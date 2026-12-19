module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocsDefs
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg

/-! # CT0 O13a: the walk baseline's frame-clean locations

`walkLocs`: 70 of the locations `WalkBase` pins (CT0 rev 5): the 39 `walkOff64` registers,
`VTTBR_EL2`, `DBGPRCR`, `DBGOSDLR`, the `DBGEN`/`SPIDEN`/`RLPIDEN`/`RTPIDEN` signals,
`__apply_effective_shareability`, and the 23 PSTATE fields `pinPS` keeps. They are outside the
cycle's prefix/fetch/mid footprint (`walkLocs_reach`), its end footprint (`walkLocs_end`) and
`Mem_read`'s OK-path frame, so a per-word census (`Cen`) keeps them.

Not here: `_EDSCR` (the prefix writes `PipeAdv`; `CycleAmbient`), and `GICC_CTLR`,
`SPESampleCounterPending/Valid`, `__GIC_Active`, `__GIC_Pending` (`Mem_read`'s OK frame). -/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
set_option autoImplicit false

theorem walkLocs_reach : ∀ l ∈ walkLocs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp,
    x.overlaps l = false := by decide +kernel

theorem walkLocs_end : ∀ l ∈ walkLocs, ∀ x ∈ endFp, x.overlaps l = false := by decide +kernel

theorem g4Locs_reach : ∀ l ∈ g4Locs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp,
    x.overlaps l = false := by decide +kernel

theorem g4Locs_end : ∀ l ∈ g4Locs, ∀ x ∈ endFp, x.overlaps l = false := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
