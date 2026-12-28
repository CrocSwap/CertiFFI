/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLDefs
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import CertiFFI.Card.Rules.Cycle.Export.ProgramRunUserSplitPL
public import CertiFFI.Card.Rules.Cycle.Export.ProgramRunUserSplitP
/-!
# M1a (P5-6b, D1746, D-NIGHT-1216, D1772.1 E1): `CycleKeepsUserSplitPL`

`cycleKeepsUserSplitPL : CycleKeepsUserSplitPL fullInventory @LandScopeQ357S @LandScopeQ357S userP
userPcall keepLocs avoidLocs`, with every model fact from the exports.

- `userP` (cycle to cycle, `keepLocs`-determined): the debug counts are chosen; no transaction.
- `userPcall` (call sites, never assumed): `userP`, the census, `Debug.Off`, `Debug.UserCtx`,
  `ExecFrame`, `NonSecureCycle` and `KernelMaintainedCfg`. This is what the exception kinds'
  frames take (sve-c). It holds at every reach's executing state `sX` (S3's `ExecW sX sX`; `userP`
  and the census by the reach frame on `keepLocs`), and it is determined by
  `avoidLocs = cfgLocs ++ midLocs ++ ctxLocs` (`userPcall_det`), so the program frame carries it
  to every call site. `PSTATE.EL` is in `avoidLocs`: the call frames keep it, and `FormAvoidsOkPL`
  asks each register update (not the declared `userLocs`, which over-approximate) to avoid it.
- The call-site scope is the run scope (`Scall = S = @LandScopeQ357S`).
- The cycle frame stays on `keepLocs` (`cycle_agree_splitPL`); `avoidLocs` is only the program frame.
- `cycleKeepsUserSplitP` and `cycleKeepsUserSplit` follow by `cycleKeepsUserSplitP_of_PL` and
  `cycleKeepsUserSplit_of_P`.
-/
open IsaWitness.Release.Export.CycleKeepsUser (keepLocs_end)
open IsaWitness.Release.Export.CycleKeepsUserOk (keeps_of_agree)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset keepLocs keepLocs_reach)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP userP_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs userPcall userPcall_at_exec userPcall_det)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
set_option autoImplicit false

open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

section Det
variable [IsaWitness.ModelIface.Step.StepFacts]

end Det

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

/-- **M1a (P5-6b), generic in the model facts.** -/
theorem cycleKeepsSplit_gen (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    CycleKeepsUserSplitPL canon @LandScopeQ357S @LandScopeQ357S userP userPcall keepLocs
      avoidLocs := by
  intro real _ _ inv s c acc t w sF H hcs hWR hRS hRT hfetch hav hK hP hcyc
  have hS0 : Agree keepLocs (seeReset s).regs t.regs :=
    cycle_agree_splitPL keepLocs_reach keepLocs_end (by decide) userPcall_det hS4 H hcs hWR hRS hRS
      hRT (userPcall_at_exec hS4 H hK hP) hfetch hav hcyc
  exact ⟨keeps_of_agree H hcs hWR hRS hK hcyc hS0,
    userP_det _ _ (agree_comp hS0 (agree_seeReset (by decide) t)) hP⟩

end Main

/-- **M1a (P5-6b, D1746, D-NIGHT-1216, D1772.1 E1).** A user cycle (from the D306 SEE reset)
whose fetched word's forms meet `FormAvoidsOkPL @LandScopeQ357S userPcall` over `avoidLocs` keeps
`CycleReadyKept` and `userP` at the next SEE reset, with every model fact from the exports. -/
theorem cycleKeepsUserSplitPL :
    CycleKeepsUserSplitPL IsaWitness.Release.Export.FormInventory.fullInventory @LandScopeQ357S
      @LandScopeQ357S userP userPcall keepLocs avoidLocs :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  cycleKeepsSplit_gen IsaWitness.Export.S4.s4_fetchInstr

/-- The `FormAvoidsOkP` form, from `cycleKeepsUserSplitPL`. -/
theorem cycleKeepsUserSplitP :
    CycleKeepsUserSplitP IsaWitness.Release.Export.FormInventory.fullInventory @LandScopeQ357S
      @LandScopeQ357S userP userPcall keepLocs avoidLocs :=
  cycleKeepsUserSplitP_of_PL cycleKeepsUserSplitPL

/-- The `FormAvoidsOk` form, from `cycleKeepsUserSplitP`. -/
theorem cycleKeepsUserSplit :
    CycleKeepsUserSplit IsaWitness.Release.Export.FormInventory.fullInventory @LandScopeQ357S
      @LandScopeQ357S userP userPcall keepLocs avoidLocs :=
  cycleKeepsUserSplit_of_P cycleKeepsUserSplitP

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
