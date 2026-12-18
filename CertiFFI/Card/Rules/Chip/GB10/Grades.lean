/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Chip.GB10.GradesDefs
public import CertiFFI.Grades.Interface.Config
public import CertiFFI.Grades.Interface.ClaimCard
public import IsaWitness.Chip.Export.InstructionFacts.GB10.MemModel

/-!
# L2 NVIDIA GB10 Security-Grade Configuration (D1629/D1640)

Layer-2 (chip-specific) configuration values ONLY for NVIDIA GB10
(10x Cortex-X925 `0xd85` r0p1 + 10x Cortex-A725 `0xd87` r0p1).
Per D1629, L2 supplies ONLY `GradeConfig` values, admissibility proofs, and the
hardware evidence ledger (`docs/grades/GB10-GRADES-LEDGER.md`); all grade
statements and predicates live at L1 (`CertiFFI.Grades.*`).

Every boolean field records **hardware feature implementation** in GB10 silicon
(NOT automatic per-process OS opt-in or user-to-user BHB mitigation; see
`docs/grades/GB10-GRADES-LEDGER.md` for `CLAIM_CONDITION`s and runtime checks):
- `ID_AA64PFR0_EL1.DIT = 1` (`/proc/cpuinfo`: `dit`) -> `dit := true`
- `ID_AA64ISAR1_EL1.SB = 1` (`/proc/cpuinfo`: `sb`) -> `sb := true`
- `ID_AA64PFR1_EL1.BT = 1` (`/proc/cpuinfo`: `bti`) -> `bti := true`
- `ID_AA64ISAR2_EL1.APA3 = 5`, `GPA3 = 1` (`paca pacg`) -> `pac := true`
- `/sys/devices/system/cpu/vulnerabilities/spec_store_bypass`:
  `Mitigation: Speculative Store Bypass disabled via prctl` (FEAT_SSBS
  implemented; requires runtime `PSTATE.SSBS = 0#1` in `CT_S0_G`) -> `ssbs := true`
- `/sys/devices/system/cpu/vulnerabilities/spectre_v2`:
  `Mitigation: CSV2, BHB` (FEAT_CSV2 implemented; user-to-user BHB is a
  separate `CLAIM_CONDITION` in `CT_S0_G`) -> `csv2 := true`
- `/sys/devices/system/cpu/vulnerabilities/meltdown`:
  `Not affected` (EL1 CSV3=1; EL0 MRS masks `PFR0.CSV3=0`) -> `csv3 := true`
-/
namespace CertiFFI.Card.Rules.Chip.GB10.Grades

set_option autoImplicit false
@[expose] public section

open CertiFFI.Grades
open IsaWitness.Chip.GB10.MemModel

theorem gb10GradeConfig_admissible : GradeConfig.Admissible gb10GradeConfig :=
  ⟨fun _ => rfl, gb10Variant_admissible⟩

theorem gb10MixedGradeConfig_admissible : GradeConfig.Admissible gb10MixedGradeConfig :=
  ⟨fun _ => rfl, gb10MixedVariant_admissible⟩

end
end CertiFFI.Card.Rules.Chip.GB10.Grades
