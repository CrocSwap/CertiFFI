/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.Locs
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims

@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open Sail ArmFull

open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.InstrFrame
set_option autoImplicit false

/-- The locations carried from `sMid` to `t` (all outside `endFp`). -/
def midLocs : List Loc :=
  kcfgLocs ++ [.field .FeatureImpl, .bInt .«__max_implemented_sveveclen»,
    .bInt .«__max_implemented_smeveclen», .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
    .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_32 .SCR, .bBitVec_64 .MDCCSR_EL0,
    .pstate .nRW]

/-- The configuration locations carried from the cycle start: `cfgLocs` and the registers that say
whether EL0 runs in the host regime. The memory-attribute condition reads them. -/
def keepLocs : List Loc :=
  cfgLocs ++ [.bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2, .bBitVec_32 .SCR]

section Main
end Main
end CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
