/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserFacts
public import IsaWitness.Release.Export.CycleKeepsUser
public import IsaWitness.Release.Export.CycleKeepsUserDefs
import IsaWitness.Release.Export.HostRegime
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrame
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.UserEndFrame
public import IsaWitness.ModelIface.Step.Export.S3SyncEnd
public import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
/-!
# M1a (P5): a user cycle keeps `CycleReadyKept` (Doug D1746, D306)

`cycleKeepsUser : CycleKeepsUser fullInventory @LandScopeQ357S keepLocs`, with every model fact
instantiated from the exports (`fullInventory` is the card's `s3Canon` table, as in the other
Release exports; `SEE ∉ keepLocs`).

The cycle runs from `s0 = seeReset s` to `t`; `CycleReadyKept (seeReset t)` comes from four
sources:
- after the program (`sMid`), S3's `ExecW` gives `StepReady`, `NonSecureCycle`,
  `KernelMaintainedCfg` and the synchronous-entry configuration. They carry to `t` by the end
  frame (`endAgree` / `endAgree_taken`), with `EDSCR` kept by `S3SyncEnd.pmu_edscr` and
  `userEnd`'s frame;
- at the cycle start (`s0`), `CycleReadyKept s0` gives the census, `noTx`,
  `CatchQuiet`, `CfgScope` and the emulator opcode. They carry to `t` on `keepLocs` by
  `cycle_agree`;
- `Debug.Off` is rebuilt from registers (`speOff_of_regs`, `brbeOff_of_regs`, `edscr_answers`).
  From `ExecW` at `sMid` come `Off sMid` (the EDSCR HDE/TDA/STATUS bits, via `Answers` uniqueness
  against `edscr_answers sMid`; the EDECCR value likewise), `UserCtx`, `CycleReady`,
  `NonSecureCycle` and `KernelMaintainedCfg`; the frame (`midLocs`, `EDSCR`) carries the registers
  they read to the reset state;
- the reset changes only `SEE` (`seeSet_restore`), and gives `seeClean`.
-/
open IsaWitness.Release.Export.CycleKeepsUser (cycleKeeps_gen)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_nRW agree_seeReset agree_tstate answers_unique census_of_agree keepLocs keepLocs_reach kmc_of_agree midLocs nonSecure_of_agree secEnc_of_agree)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
set_option autoImplicit false

open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

/-! ## Register facts -/

/-! ## The cycle -/

section Main
variable [hPmu : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [hUE : IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]

variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] [IsaWitness.ModelIface.Step.StepFacts]

end Main

/-- **M1a (P5).** A user cycle (from the D306 SEE reset) whose fetched word's forms avoid
`keepLocs` keeps `CycleReadyKept` at the next SEE reset, with every model fact from the exports (no
open hypothesis). `fullInventory` is the card's canonical table (`s3Canon`). -/
theorem cycleKeepsUser :
    CycleKeepsUser IsaWitness.Release.Export.FormInventory.fullInventory @LandScopeQ357S keepLocs :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  cycleKeeps_gen IsaWitness.Export.S4.s4_fetchInstr

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
