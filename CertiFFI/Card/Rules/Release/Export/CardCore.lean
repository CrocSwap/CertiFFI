/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Cycle.Export.UserCycleParts
public import CertiFFI.Card.Rules.Release.Export.CardCycle
public import CertiFFI.Card.Rules.Release.Export.CardProgress
public import CertiFFI.Card.Rules.Release.Export.CardNoRetry
public import IsaWitness.Cycle.Export.S3Fetch
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
/-!
# IsaWitness.Release.Export.CardCore

D2 core (progress at one card pc). The S3 bundle holds at the cycle start `u = seeReset s`, and
no interrupt is pending (`QuietPend`). The fetched word is pinned to `w0`, which is a non-SEE-raiser
whose reached forms run normally (`FormRunOkAt`). Then a user cycle exists.

Route:
- D2b: the cycle's own draw is not taken.
- `s3_body_of_notTaken_proved` (l6-prove): the run is `.ok` and the outcome either ends at EL0 or
  is a synchronous entry or a no-target retry, each with its run evidence.
- The synchronous entries are refuted by the evidence. A fetch entry needs the fetch to fail after
  the prefix (refuted by `hfetch`). A taken or undefined entry needs the form run to fail (refuted
  by `FormRunOkAt`).
- The retry is refuted by D2d.
- EL0 gives `UserCycle` (CardCycle).
-/

@[expose] public section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardProgress
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardCore
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardProgress
open CertiFFI.Card.Rules.Release.Export.CardNoRetry CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

/-- **D2 core.** -/
theorem progress_core [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon inv (seeReset s) c acc) (hCfg : CfgScope (seeReset s))
    (wr : WitnessedRetry inv (seeReset s) c acc)
    (hS : S3RunScope real @LandScopeQ357S inv (seeReset s))
    (hq : QuietPend (seeReset s).regs)
    (w0 : BitVec 32)
    (hw0 : ∀ sF sX drawn w, ReachExec (seeReset s) sF sX drawn w → w = w0)
    (hok : FormRunOkAt real inv (seeReset s) w0)
    (hnr : NonRaiserWord w0 = true)
    (hinv : ∀ f W, inv f = some W → fullInventory f = some W)
    (hfetch : ∀ s4 drawn, ReachFetch (seeReset s) s4 drawn →
      ∃ r sF, (__FetchInstr (seeReset s).regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .ok r sF) :
    ∃ t, UserCycle real inv s t := by
  have r := H.ready
  have user : Debug.UserCtx (seeReset s) :=
    ⟨r.el0, r.aarch64, r.noAArch32Above, r.securityEncoding, r.aa64el0, r.census.pmuCounters⟩
  obtain ⟨req, s1, hd, htpi, -⟩ :=
    quiet_cycleTakePending user (noNmi_of_intCfg H.intCfg) hq
  obtain ⟨t, hrun, hout, hcase, -⟩ :=
    s3_body_of_notTaken_proved real inv (seeReset s) c acc H hCfg wr hS hd htpi
  have hnoRetry : ¬ NoTargetRetryV2 real inv (seeReset s) t :=
    not_noTargetRetry hinv (fun sF sX drawn w f reach hf =>
      nonRaiser_of_word hnr f (hw0 sF sX drawn w reach ▸ hf))
  have hel : t.regs.PSTATE.EL = 0#2 := by
    rcases hcase with h | ⟨cls, hs⟩ | hr
    · exact h
    · exfalso
      cases hs with
      | fetch _ s4 _ drawn hreach hseg _ _ =>
        obtain ⟨_, _, hok4⟩ := hfetch s4 drawn hreach
        rw [hok4] at hseg; cases hseg
      | taken _ sF sX sExec _ drawn w d cs hexec hform hrun' _ _ =>
        have := hw0 sF sX drawn w hexec; subst this
        obtain ⟨_, hok', _⟩ := hok sF sX sExec drawn d cs hexec hform
        rw [hok'] at hrun'; cases hrun'
      | undefined sF sX sExec _ drawn w d cs _ hexec hform hrun' _ _ _ =>
        have := hw0 sF sX drawn w hexec; subst this
        obtain ⟨_, hok', _⟩ := hok sF sX sExec drawn d cs hexec hform
        rw [hok'] at hrun'; cases hrun'
    · exact absurd hr hnoRetry
  have hout' : CycleOutcome real inv (seeReset s) t := by
    rcases hout with h | h
    · exact h
    · exact absurd h hnoRetry
  exact ⟨t, userCycle_of_el0 hrun hout' hel⟩

/-- **D2 core, word side discharged.** The core with `hw0` and `hfetch` derived from the code word
at the cycle start (`fetchWord? u u.PC = some w0`, as `fetchWord_of_code` gives from `CodeAtPC`)
and `FetchScopeF u`. The fetch after the prefix returns `w0` (`fetch_ok_of_reach`, l6-prove), and
by determinism every reached word is `w0`. -/
theorem progress_of_code [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon inv (seeReset s) c acc) (hCfg : CfgScope (seeReset s))
    (wr : WitnessedRetry inv (seeReset s) c acc)
    (hS : S3RunScope real @LandScopeQ357S inv (seeReset s))
    (hq : QuietPend (seeReset s).regs)
    (w0 : BitVec 32)
    (hw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w0)
    (sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s))
    (hok : FormRunOkAt real inv (seeReset s) w0)
    (hnr : NonRaiserWord w0 = true)
    (hinv : ∀ f W, inv f = some W → fullInventory f = some W) :
    ∃ t, UserCycle real inv s t := by
  have fetchOk := fun s4 drawn (hr : ReachFetch (seeReset s) s4 drawn) =>
    IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hr hw sc
  refine progress_core H hCfg wr hS hq w0 ?_ hok hnr hinv
    (fun s4 drawn hr => (fetchOk s4 drawn hr).elim fun sF h => ⟨_, sF, h⟩)
  rintro sF sX drawn w ⟨s4, hRF, hF, -⟩
  obtain ⟨sF', h⟩ := fetchOk s4 drawn hRF
  rw [h] at hF
  cases hF
  rfl

end CertiFFI.Card.Rules.Release.Export.CardCore
end
