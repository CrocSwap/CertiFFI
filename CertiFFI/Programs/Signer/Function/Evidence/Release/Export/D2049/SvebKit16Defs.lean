/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundlesDefs
public import CertiFFI.Card.Tests.State.S3RebuildStartW11
public import CertiFFI.Card.Rules.Release.Export.SvebLdpAvoid
public import CertiFFI.Card.Bridge.Release.Export.TwoRunSeeReset
public import CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit16
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
open CertiFFI.Card.Tests.State.W11 CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-- Public memory of the CT0 pair: every byte outside the two secret limbs. -/
abbrev pubK : Nat → Prop := fun p => ¬ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK p

/-- The CT0 pair's label: the rebuild locations public, the EL0 invariant. -/
abbrev labK : Lab := { pub := rebuildLocs, pubMem := pubK, inv := fun r => r.PSTATE.EL = 0#2 }

/-- `labK` with the EL0 state invariant. -/
abbrev slabK : SLab := { lab := labK, sinv := fun s => s.regs.PSTATE.EL = 0#2 }

/-- Three registers outside the rebuild frame and the cycle footprints. -/
abbrev outExtra : List Loc :=
  [.bSignal .DBGEN, .bVector_Bool_32 .SPESampleCounterValid, .bOption_InterruptID .__GIC_Active]

/-- The frame of `cycle_keeps_outside`: the rebuild locations and `outExtra`. -/
abbrev outLocs : List Loc := rebuildLocs ++ outExtra

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit16
