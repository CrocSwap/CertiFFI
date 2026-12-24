/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.Observer
public import CertiFFI.Grades.Interface.Relation
public import CertiFFI.Grades.Interface.CT0
public import CertiFFI.Grades.Interface.Config
public import CertiFFI.Grades.Interface.CT1
public import CertiFFI.Grades.Interface.CT2
public import CertiFFI.Grades.Interface.Speculative
public import CertiFFI.Grades.Interface.Evidence
public import CertiFFI.Grades.Interface.Fault
public import CertiFFI.Grades.Interface.ClaimCard
public import CertiFFI.Grades.Lift

/-!
# Export Root for `CertiFFI.Grades` (D1634/D1640, Deliverables 1 & 2)

## Canonical V4 Grade Contracts (HIGH-E..P, MED-3..14, LOW-3..10)
Drafts, see the notes in Grades/Interface: none of these counts for a claim yet.
ONLY **`TypedClaimCard` / `ClaimCardV5.Holds*`** (fixing `step := modelCycleStep real`,
proved deterministic by `modelCycleStep_det` per MED-V1) is a valid release claim;
bare `CT*_V5` definitions are internal building blocks (or require `CT0V5Det`).
Canonical V5 contracts (`CT0V5Det`, `CT0V5`, `CT1V5`, `CT2_R0_V5`..`CT2_R4_V5`,
`CT_S0_V5`, `FR0_V5`..`FR2_V5`, instantiated via typed `ClaimCardV5`) count for
a release security/fault grade (`∀-liveness` to `RunToReturn`, closing HIGH-Q
and MED-T/U; gate MUST print ABI `pub`/`pubMem`/`pol`/`outRegions`/`outLocs`/
`outMem` alongside the target signature). Earlier V4/V3/V2/G/D1 stubs are
deprecated and retained only for C2f compatibility. Original V4 notes:
(no caller-chosen `retPC`; return requires BOTH `x30 ∉ img` AND `RunToReturn`
exiting via a `RET`/`RETAA`/`RETAB`/`ERET`/`ERETAA`/`ERETAB` instruction to
ABI `ReturnFrom s` = `PC = entry x30 ∧ SP_EL0 = entry SP_EL0`):
- **CT0**: `CT0V4` (`InvAdmissibleV4` + `img`-to-mem binding + `RunToReturn`
  liveness + full-run/prefix CT0) + `TwoRunStepFullP` / `TwoRunStepFull`
- **CT1**: `CT1V4` (`GradeConfig.Admissible` + `cfg.dit = true` + `CT0V4` +
  `ImageBoundV3` + `PSTATE.DIT = 1#1` + `isDitWordV2` + `isSveSmeWordV2` +
  `insnOperandLocsV3`)
- **CT2**: complete ladder `CT2_R0_V4`, `CT2_R1_V4`, `CT2_R2_V4`, `CT2_R3_V4`,
  `CT2_R4_V4` (`CT0V4` + `ImageBoundV3` + `ResiduePolicy.WellFormedV2`)
- **CT-S0**: `CT_S0_V4` (`CT_S0_V3` + `x30 ∉ img` + `RunToReturn` liveness)
- **FR0 / FR1 / FR2**: `FR0_V4`, `FR1_V4`, `FR2_V4` (`OutSpecWellFormed`,
  `RunToReturn` liveness, `x30 ∉ img`, fixed `OutputsMatch`, decided `checkVal`
  at `checkPC` with rejection-to-abort edge, `FaultedRunFrom` at own halt)

## Claim-Site Instantiation Rules (MED-S & MED-inherent)
- `step`: fixed at claim instantiation in `IsaWitness.Release.*` to the Sail
  architectural fetch-decode-execute cycle relation (e.g. `__TopLevel` /
  `FormsStepAll.formsStep_all`; `Std.Grades` does not open `ArmFull` per C9).
- `cfg`: fixed at claim instantiation to the L2 chip export (e.g.
  `IsaWitness.Chip.GB10.Grades.gb10GradeConfig`).
- `refState` (in `FR0_V4`/`FR1_V4`): fixed to the target's functional spec.
- `pub`/`pubMem`, `pol`/`outRegions`, `outLocs`/`outMem`: printed by the
  release gate bound to the target ABI signature.
- All earlier stubs (pre-V4) are DEPRECATED and retained only for C2f.
- `CT_S1` and `CT_P` are research/on-demand only; `CT_T` is empirical only.
- Canonical architectural observer: `gradeCycleObs` (write payload erased).
-/
namespace CertiFFI.Grades.Export.Core
export CertiFFI.Grades (CT0V3 CT1V3 insnOperandLocsV3)
end CertiFFI.Grades.Export.Core
