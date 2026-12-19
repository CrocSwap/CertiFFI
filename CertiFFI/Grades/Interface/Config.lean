/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Std.MemModel.Variant

/-!
# Generic L1 Security-Grade Hardware Configuration (D1629/D1640, [F])

Chip-agnostic hardware capability record (`GradeConfig`) and admissibility
predicate (`GradeConfig.Admissible`). L2 chip packages (e.g. GB10) supply ONLY
configuration values, an `Admissible` proof, and their evidence ledger.
-/
@[expose] public section
namespace CertiFFI.Grades
set_option autoImplicit false

/-- Chip-agnostic hardware capability configuration for security grades. -/
structure GradeConfig where
  dit : Bool
  sb : Bool
  ssbs : Bool
  csv2 : Bool
  csv3 : Bool
  bti : Bool
  pac : Bool
  memConfig : IsaWitness.Std.MemModel.ChipMemConfig

/-- L1 admissibility predicate for `GradeConfig` (D1629). -/
def GradeConfig.Admissible (cfg : GradeConfig) : Prop :=
  (cfg.csv3 = true → cfg.csv2 = true) ∧
  IsaWitness.Std.MemModel.Variant.Admissible cfg.memConfig.variant


/-! ## MED-9 Field Semantics Notice (Additive)

Every boolean field in `GradeConfig` records **hardware feature implementation**
in silicon (as evidenced in the chip's L2 ledger), NOT whether per-process OS
opt-in or user-to-user software mitigations are active:
* `dit`: `FEAT_DIT` implemented (runtime `PSTATE.DIT = 1` checked by `CT1G`).
* `sb`: `FEAT_SB` implemented (`SB` barrier available).
* `ssbs`: `FEAT_SSBS` implemented (does NOT alone discharge `v4_ssb`; runtime
  `PSTATE.SSBS = 0#1` is required by `CT_S0_G`).
* `csv2`: `FEAT_CSV2` implemented (does NOT alone discharge `v2_bhb`; explicit
  BHB mitigation / `CLAIM_CONDITION` is required by `CT_S0_G`).
* `csv3`, `bti`, `pac`: `FEAT_CSV3`, `FEAT_BTI`, `FEAT_PAuth` implemented.
-/

end CertiFFI.Grades
