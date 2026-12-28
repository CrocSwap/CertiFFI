/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserOkFacts
public import IsaWitness.Release.Export.CycleKeepsUserOk
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameOk
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUserOk
/-!
# M1a (P5, D1746 option 1 + 2b): `CycleKeepsUserOk`

`cycleKeepsUserOk : CycleKeepsUserOk fullInventory @LandScopeQ357S userP keepLocs`, with every
model fact from the exports. It is `cycleKeepsUser`'s proof with the cycle frame `cycle_agree_P`
(`FormAvoidsOk`'s per-call frames under the call-site precondition `userP`) in place of
`cycle_agree`.

`userP`: the three debug-resource counts are chosen (`≠ -1`, so the lazy draws in
`C27cEnsureDebugConfig` do not run on a call's normal path) and no transaction is open (TME absent
or `TSTATE.depth = 0`). It reads only `keepLocs` (`userP_det`), so the frame carries it to every call
site and to the next reset.
-/
open IsaWitness.Release.Export.CycleKeepsUser (keepLocs_end)
open IsaWitness.Release.Export.CycleKeepsUserOk (keeps_of_agree)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_nRW agree_seeReset agree_tstate answers_unique census_of_agree keepLocs keepLocs_reach kmc_of_agree midLocs nonSecure_of_agree secEnc_of_agree)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP userP_det)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
set_option autoImplicit false

open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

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

/-- **M1a (P5, option 1 + 2b), generic in the model facts.** -/
theorem cycleKeepsOk_gen (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    CertiFFI.Card.Rules.Std.Cycle.CycleKeepsUserOk canon @LandScopeQ357S userP keepLocs := by
  intro real _ _ inv s c acc t w sF H hcs hWR hRS hRT hfetch hav hK hP hcyc
  have hS0 : Agree keepLocs (seeReset s).regs t.regs :=
    cycle_agree_P keepLocs_reach keepLocs_end userP_det hS4 H hcs hWR hRS hRS hRT hfetch hav hP hcyc
  exact ⟨keeps_of_agree H hcs hWR hRS hK hcyc hS0,
    userP_det _ _ (agree_comp hS0 (agree_seeReset (by decide) t)) hP⟩

end Main

/-- **M1a (P5, D1746 option 1 + 2b).** A user cycle (from the D306 SEE reset) whose fetched word's
forms meet `FormAvoidsOk @LandScopeQ357S userP keepLocs` keeps `CycleReadyKept` and `userP` at the
next SEE reset, with every model fact from the exports (no open hypothesis). -/
theorem cycleKeepsUserOk :
    CertiFFI.Card.Rules.Std.Cycle.CycleKeepsUserOk IsaWitness.Release.Export.FormInventory.fullInventory
      @LandScopeQ357S userP
      keepLocs :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  cycleKeepsOk_gen IsaWitness.Export.S4.s4_fetchInstr

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
