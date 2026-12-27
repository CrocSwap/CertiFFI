/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardExit
public import IsaWitness.Release.Export.ActualFetch
public import IsaWitness.Release.Export.FetchFaultAt
/-!
# IsaWitness.Release.Export.CardFetchAbort

D2376 V2f (migration tolerance, Doug D2382/D2387): a card cycle whose instruction fetch faults.
When every alternative of the instruction translation at the PC faults (the page was unmapped or
its access flag cleared by the kernel, without a hardware update) and the PC is 4-aligned, a cycle
that ends above EL0 is either
* an interrupt entry (`InterruptOutcome`, the existing IRQ path), or
* an instruction abort taken by the fetch itself (`.instrAbort`, from the pre-fetch state `s4`):
  its entry is `AArch64_TakeException el rec u.PC 0`, so ELR is the faulting PC, and the user
  register projection of the end state is the start state's (`projRegs`).
The split is S3's (`s3_partInterrupt`, `s3_body_of_notTaken_proved`); the abort arm is
`UserFetchFaultAt.fetchFault_at` / `UserActualEntry.fetch_regs`. The SVC, undefined and taken-program
    arms all reach
`__DecodeExecute`, which needs a successful fetch: excluded.
-/

open IsaWitness.Release.Export.ActualEntry (fetch_regs)
open IsaWitness.Release.Export.FetchFaultAt (fetchFault_at)
@[expose] public section
open IsaWitness.Release.Export.ActualEntry
open IsaWitness.Release.Export.FetchFaultAt
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardFetchAbort
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.ModelIface.Arch.S3Fetch
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry
open IsaWitness.Release.Export.ActualEntry IsaWitness.Release.Export.FetchFaultAt

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **D2376 V2f.** A card cycle at a faulting, 4-aligned fetch that ends above EL0 is an interrupt
entry or the fetch's own instruction abort. In the abort arm the entry returns to `u.PC`
(`AArch64_TakeException el rec u.PC 0`), the receipt is from the pre-fetch state `s4` (which is
`u` off the fetch prelude's writes), and the user register projection is `u`'s. -/
theorem el_ne0_fetchAbort_poll
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (hal : u.regs._PC.toNat % 4 = 0)
    (hall : ∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc true) u.regs._PC).alts, alt.outcome = .fault k lvl)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    ((¬ (∃ req s0 s1, cycleDraws u = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1)) ∧
      (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s')) ∨
    ∃ (s4 tE : State) (drawn : __InstrEnc × BitVec 32),
      ReachFetch u s4 drawn ∧
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .instrAbort s4 tE ∧ SyncEnd tE s' ∧
      projRegs s' = projRegs u ∧
      ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
        fetchEntryFp.restore s4.regs entry.regs = s4.regs ∧
        AArch64_TakeException el rec u.regs._PC 0 entry =
          .error (.User (.Error_ExceptionTaken ())) tE := by
  by_cases hp : (∃ req s0 s1, cycleDraws u = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1)
  rotate_left
  · obtain ⟨req, s0, hd, htaken | ⟨s1, htpi⟩⟩ :=
      IsaWitness.Export.S3Interrupt.s3_partInterrupt inv u c acc H
    · obtain ⟨t, hcatch, cls, hP, hInt, -⟩ :=
        htaken (do resetCheck; (userBody (real := real) : SailM Unit))
      have htop := IsaWitness.Cycle.Proof.S3V2Top.Leaves.topLevel_eq real u H.ready.cfg.debugOff
      rw [htop] at hrun
      simp only [bind, EStateM.bind, hd] at hrun
      simp only [bind] at hcatch
      rw [hcatch] at hrun
      cases hrun
      exact .inl ⟨hp, cls, hP, hInt⟩
    · exact absurd ⟨req, s0, s1, hd, htpi⟩ hp
  obtain ⟨req, s0, s1, hd, htpi⟩ := hp
  obtain ⟨t, hrun', -, hcase, -, -⟩ :=
    s3_body_of_notTaken_proved real inv u c acc H hCfg wr hS hd htpi
  have ht : s' = t := (EStateM.Result.ok.inj (hrun.symm.trans hrun')).2
  subst ht
  -- the fetch from any pre-fetch state of this run faults
  have hfail := fun s4 drawn (hr : ReachFetch u s4 drawn) => fetchFault_at H hr hal hall
  have noExec : ∀ sF sX drawn w, ¬ ReachExec u sF sX drawn w := by
    rintro sF sX drawn w ⟨s4, hRF, hF, -⟩
    obtain ⟨_, hbad, -⟩ := hfail s4 drawn hRF
    rw [hbad] at hF; cases hF
  rcases hcase with h | ⟨cls, hs⟩ | hr
  · exact absurd h hel
  · cases hs with
    | fetch _ s4 tE drawn hreach hseg _ hend =>
      obtain ⟨tE', hbad, hout, -, entry, el, rec, hres, -, -, htake, -⟩ := hfail s4 drawn hreach
      have he : tE' = tE := by
        rw [hbad] at hseg; cases hseg; rfl
      subst he
      exact .inr ⟨s4, tE', drawn, hreach, hbad, hout, hend,
        fetch_regs H hreach hbad hend hel, entry, el, rec, hres, htake⟩
    | taken _ sF sX _ _ drawn w _ _ hexec _ _ _ _ => exact absurd hexec (noExec sF sX drawn w)
    | undefined sF sX _ _ drawn w _ _ _ hexec _ _ _ _ _ => exact absurd hexec (noExec sF sX drawn w)
  · obtain ⟨sF, sX, drawn, w, -, -, -, -, -, -, hexec, -⟩ := hr
    exact absurd hexec (noExec sF sX drawn w)

/-- Projection forgetting the interrupt poll. -/
theorem el_ne0_fetchAbort
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (hal : u.regs._PC.toNat % 4 = 0)
    (hall : ∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc true) u.regs._PC).alts, alt.outcome = .fault k lvl)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s') ∨
    ∃ (s4 tE : State) (drawn : __InstrEnc × BitVec 32),
      ReachFetch u s4 drawn ∧
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .instrAbort s4 tE ∧ SyncEnd tE s' ∧
      projRegs s' = projRegs u ∧
      ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
        fetchEntryFp.restore s4.regs entry.regs = s4.regs ∧
        AArch64_TakeException el rec u.regs._PC 0 entry =
          .error (.User (.Error_ExceptionTaken ())) tE := by
  exact Or.imp And.right id (el_ne0_fetchAbort_poll I hI H hCfg wr hS hal hall hrun hel)

end CertiFFI.Card.Rules.Release.Export.CardFetchAbort
end
