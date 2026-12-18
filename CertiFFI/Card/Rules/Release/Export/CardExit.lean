/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardNoRetryG
public import IsaWitness.Cycle.Export.S3Interrupt
/-!
# IsaWitness.Release.Export.CardExit

E1 (surge; for the join's entry frame, l6-prove): a card body cycle that ends above EL0 is an
interrupt entry. The progress core keyed on the cycle's own interrupt poll, not on `QuietPend`:
- `body_of_poll`: if the poll returns `false`, the cycle is a user cycle ending at EL0.
- `el_ne0_interrupt`: if the cycle ends above EL0, it took a pending interrupt
  (`InterruptOutcome` for an IRQ, FIQ or SError).
The split comes from S3's interrupt part (`s3_partInterrupt_proved`): the poll is taken (an
interrupt entry, `ExcEnd`) or returns `false`. A pending-but-masked interrupt does not block the
card.
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardNoRetry
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardExit
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.UserView IsaWitness.ModelIface.Arch.S3Fetch
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardNoRetryG

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **Progress keyed on the poll.** When the cycle's interrupt poll returns `false`, the cycle runs
to EL0 with a `CycleOutcome`. -/
theorem body_of_poll
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u) (w0 : BitVec 32)
    (hw : fetchWord? u u.regs._PC = some w0) (sc : FetchScopeF u)
    (hok : FormRunOkAt real inv u w0) (hnr : NonRaiserWord w0 = true)
    {req : InterruptReq} {s0 s1 : State} (hd : cycleDraws u = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1) :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) u = .ok () t ∧ CycleOutcome real inv u t ∧
      t.regs.PSTATE.EL = 0#2 := by
  have fetchOk := fun s4 drawn (hr : ReachFetch u s4 drawn) =>
    IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hr hw sc
  have hw0 : ∀ sF sX drawn w, ReachExec u sF sX drawn w → w = w0 := by
    rintro sF sX drawn w ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', h⟩ := fetchOk s4 drawn hRF
    rw [h] at hF
    cases hF
    rfl
  obtain ⟨t, hrun, hout, hcase, -⟩ :=
    s3_body_of_notTaken_proved real inv u c acc H hCfg wr hS hd htpi
  have hnoRetry : ¬ NoTargetRetryV2 real inv u t :=
    not_noTargetRetryG I hI H.invCanon (fun sF sX drawn w f reach hf =>
      nonRaiser_of_word hnr f (hw0 sF sX drawn w reach ▸ hf))
  have hel : t.regs.PSTATE.EL = 0#2 := by
    rcases hcase with h | ⟨cls, hs⟩ | hr
    · exact h
    · exfalso
      cases hs with
      | fetch _ s4 _ drawn hreach hseg _ _ =>
        obtain ⟨_, hok4⟩ := fetchOk s4 drawn hreach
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
  have hout' : CycleOutcome real inv u t := by
    rcases hout with h | h
    · exact h
    · exact absurd h hnoRetry
  exact ⟨t, hrun, hout', hel⟩

/-- **E1.** A card cycle ending above EL0 is an interrupt entry. -/
theorem el_ne0_interrupt
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u) (w0 : BitVec 32)
    (hw : fetchWord? u u.regs._PC = some w0) (sc : FetchScopeF u)
    (hok : FormRunOkAt real inv u w0) (hnr : NonRaiserWord w0 = true)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    ∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s' := by
  obtain ⟨req, s0, hd, htaken | ⟨s1, htpi⟩⟩ :=
    IsaWitness.Export.S3Interrupt.s3_partInterrupt inv u c acc H
  · obtain ⟨t, hcatch, cls, hP, hInt, -⟩ :=
      htaken (do resetCheck; (userBody (real := real) : SailM Unit))
    have htop := IsaWitness.Cycle.Proof.S3V2Top.Leaves.topLevel_eq real u H.ready.cfg.debugOff
    rw [htop] at hrun
    simp only [bind, EStateM.bind, hd] at hrun
    simp only [bind, EStateM.bind] at hcatch
    rw [hcatch] at hrun
    cases hrun
    exact ⟨cls, hP, hInt⟩
  · obtain ⟨t, htop, -, h0⟩ :=
      body_of_poll I hI H hCfg wr hS w0 hw sc hok hnr hd htpi
    rw [htop] at hrun
    cases hrun
    exact absurd h0 hel

end CertiFFI.Card.Rules.Release.Export.CardExit
end
