/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit18Defs
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope
/-!
# `Release.Export.D2049.SvebKit18`: D2049 witnesses for `CfgCarry.mte4PAuth2` and `ls64Dep`

Both fields are implications whose premise is false at every card state (no FEAT_MTE4, no
FEAT_LS64_V/ACCDATA). `stM` is lessThanBit's CT0 state `stK true` with FEAT_MTE4 (191),
FEAT_PAuth2 (151), FEAT_LS64 (157) and FEAT_LS64_V (159) set; every `CfgCarry` field is decided
at it, so both premises hold at a state that carries the whole structure.
-/
open IsaWitness.Release.Export.S3RebuildCfg (CfgCarry)
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit18
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Every `CfgCarry` field, decided at `stM`. -/
theorem cfgM : CfgCarry stM := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [CycleSynchronousEntryConfig, CycleInterruptEntryConfig, EntryLivenessConfig,
      noAArch32Above, ImplementationParametersWellFormed, ValidImplementedVectorLength,
      NonSecureCycle, PerfUserAccessOff]) <;>
    decide +kernel

/-- D2049 joint witness of: S3RebuildCfg.CfgCarry.mte4PAuth2. -/
theorem w_mte4PAuth2 : ∃ s, CfgCarry s ∧ featureAt s.regs .FEAT_MTE4 = true := by
  exact ⟨stM, cfgM, by decide +kernel⟩

/-- D2049 joint witness of: S3RebuildCfg.CfgCarry.ls64Dep. -/
theorem w_ls64Dep : ∃ s, CfgCarry s ∧ (featureAt s.regs .FEAT_LS64_V = true ∨
    featureAt s.regs .FEAT_LS64_ACCDATA = true) := by
  exact ⟨stM, cfgM, .inl (by decide +kernel)⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit18
