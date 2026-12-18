/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardExit
public import IsaWitness.ModelIface.Arch.Export.S3InterruptRoute
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
public import IsaWitness.ModelIface.Arch.Export.Vector81
/-!
# IsaWitness.Release.Export.CardExitHcr

E1' (surge; boss 10:49Z): `CardExit.el_ne0_interrupt` plus the HCR_EL2 effect. Under `RouteQuiet`
(QuietPend's routing half, `TGE = 1 ∨ AMO = IMO = FMO = 0`; no new premise), a card cycle that
ends above EL0 is an interrupt entry that leaves HCR_EL2 unchanged. The virtual SError entry
(`cls = .serror`, the only interrupt entry that writes HCR_EL2) is not selectable under
`RouteQuiet`. This supplies the join's `hhcr` (l6-prove E2, `view_of_interrupt`).
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardExit
open CertiFFI.Card.Rules.Release.Export.CardNoRetry
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardExitHcr
open IsaWitness.ModelIface.Model
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.ModelIface.Arch.S3Fetch
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardNoRetryG CertiFFI.Card.Rules.Release.Export.CardExit

/-- QuietPend's routing half: no virtual interrupt is routable from EL0. -/
def RouteQuiet (r : Regs) : Prop :=
  _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) = 1#1 ∨
    (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) = 0#1 ∧
      _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get r) = 0#1 ∧
      _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get r) = 0#1)

theorem routeQuiet_of_quietPend {r : Regs}
    (h : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend r) : RouteQuiet r := h.2

private theorem answers_same {α : Type} {q : SailM α} {s t : State} {v : α}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (he : t.events = s.events) (h : Debug.Answers q s v) : Debug.Answers q t v :=
  fun u hu => h u ⟨hu.1.trans hr, hu.2.1.trans hm, hu.2.2.1.trans ht, hu.2.2.2.trans he⟩

private theorem off_same {s t : State} (h : Debug.Off s) (hs : Drive.Same s t) :
    Debug.Off t :=
  ⟨hs.1 ▸ h.mdscr,
   ⟨let ⟨w, ha, h1, h2, h3⟩ := h.noHalt.edscr
    ⟨w, answers_same hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 ha, h1, h2, h3⟩,
    answers_same hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h.noHalt.edeccr,
    hs.1 ▸ h.noHalt.edecr⟩,
   answers_same hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h.speOff,
   hs.1 ▸ h.speIdle,
   hs.1 ▸ answers_same hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h.brbeOff⟩

private theorem same_trans {s t u : State} (h1 : Drive.Same s t) (h2 : Drive.Same t u) :
    Drive.Same s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem cycleDraws_same {s s0 : State} {req : InterruptReq} (hoff : Debug.Off s)
    (hd : cycleDraws s = .ok req s0) : Drive.Same s s0 := by
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  obtain ⟨u, hu, hsame⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, hu2, hsame2⟩ := hw u hsame
  have hH : ∃ u', Halted () s = .ok false u' ∧ Drive.Same s u' := by
    unfold Halted
    rcases hst with h1 | h2
    · refine ⟨u, ?_, hsame⟩
      simp only [bind, EStateM.bind, hu, h1, beq_self_eq_true, ite_true, pure, EStateM.pure,
        Bool.not_true]
    · refine ⟨u2, ?_, same_trans hsame hsame2⟩
      simp only [bind, EStateM.bind, hu, h2, show (2#6 == 1#6) = false from rfl,
        Bool.false_eq_true, ite_false, hu2, beq_self_eq_true, pure, EStateM.pure, Bool.not_true]
  obtain ⟨u', hH, hsame'⟩ := hH
  unfold cycleDraws undefined_InterruptReq at hd
  simp only [bind, EStateM.bind, PreSail.undefined_bool_at, PreSail.chooseAt,
    EStateM.get, get, getThe, MonadStateOf.get, hH, pure, EStateM.pure] at hd
  have hEq : s0 = u' := (EStateM.Result.ok.inj hd).2.symm
  subst hEq
  exact hsame'

private theorem interruptCatch_taken (req : InterruptReq) (k : SailM Unit) {s0 t : State}
    (h : TakePendingInterrupts req s0 = .error (.User (.Error_ExceptionTaken ())) t) :
    interruptCatch req k s0 = .ok () t := by
  unfold interruptCatch
  simp only [sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, bind, EStateM.bind, h]
  rfl

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [hInt : IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [hSync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **E1'.** Under `RouteQuiet`, a card cycle ending above EL0 is an IRQ/FIQ/SError entry that
leaves HCR_EL2 unchanged. -/
theorem el_ne0_interrupt_hcr
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u) (w0 : BitVec 32)
    (hw : fetchWord? u u.regs._PC = some w0) (sc : FetchScopeF u)
    (hok : FormRunOkAt real inv u w0) (hnr : NonRaiserWord w0 = true)
    (hroute : RouteQuiet u.regs)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    ∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s' ∧
      Register.HCR_EL2.get s'.regs = Register.HCR_EL2.get u.regs := by
  obtain ⟨cls, hcls, hInt'⟩ := el_ne0_interrupt I hI H hCfg wr hS w0 hw sc hok hnr hrun hel
  refine ⟨cls, hcls, hInt', ?_⟩
  obtain ⟨req, s0, hd, -⟩ := IsaWitness.Export.S3Interrupt.s3_partInterrupt inv u c acc H
  have hsame : Drive.Same u s0 := cycleDraws_same H.ready.cfg.debugOff hd
  have hUser0 : Debug.UserCtx s0 :=
    { el0 := hsame.1 ▸ H.ready.el0
      aarch64 := hsame.1 ▸ H.ready.aarch64
      aa64el0 := hsame.1 ▸ H.ready.aa64el0
      noAArch32Above := hsame.1 ▸ H.ready.noAArch32Above
      securityEncoding := hsame.1 ▸ H.ready.securityEncoding
      pmuCounters := hsame.1 ▸ H.ready.census.pmuCounters }
  have hOff0 : Debug.Off s0 := off_same H.ready.cfg.debugOff hsame
  obtain ⟨entryCfg, noNmi, noTme, ras⟩ := H.intCfg
  have hEdscr0 : (Register._EDSCR.get s0.regs).extractLsb' 0 6 ∈
      ([1#6, 2#6] : List (BitVec 6)) := by
    rw [hsame.1]
    exact hSync.edscrOk_of_off u H.ready.cfg.debugOff
  rcases hInt.takePendingInterrupts_transported_arch s0 req hUser0 hOff0
      (hsame.1 ▸ entryCfg) (hsame.1 ▸ noNmi) (hsame.1 ▸ noTme) (hsame.1 ▸ ras) hEdscr0 with
    ⟨s1, htpi, -⟩ | ⟨t, -, -, -, htpi, -⟩
  · obtain ⟨t, htop, -, h0⟩ := body_of_poll I hI H hCfg wr hS w0 hw sc hok hnr hd htpi
    rw [htop] at hrun
    cases hrun
    exact absurd h0 hel
  · have hcatch :=
      interruptCatch_taken req (do resetCheck; (userBody (real := real) : SailM Unit)) htpi
    have htop := IsaWitness.Cycle.Proof.S3V2Top.Leaves.topLevel_eq real u H.ready.cfg.debugOff
    rw [htop] at hrun
    simp only [bind, EStateM.bind, hd] at hrun
    simp only [bind, EStateM.bind] at hcatch
    rw [hcatch] at hrun
    cases hrun
    have hr0 : RouteQuiet s0.regs := hsame.1 ▸ hroute
    rw [IsaWitness.Export.S3InterruptRoute.takePending_hcr_of_route s0 req hUser0 hOff0
      (hsame.1 ▸ entryCfg) (hsame.1 ▸ noNmi) (hsame.1 ▸ noTme) hEdscr0 hr0 htpi, hsame.1]

/-- **Kit lemma (l6-prove `hlow`, `hNoEmu`, `hNoSvc`).** Under `RouteQuiet`, a card cycle ending
above EL0 is a physical IRQ entry at vector offset `0x80`: the entry PC's bits [8:7] are `1`
(`entryKindOf = .irq`, never `.sync`), and with `SCR_EL3.IRQ = 0` the target is not EL3.

Dependency: the model's physical survey never reports a FIQ or an SError (`FIQPending () =
(false, false)`, `IsPhysicalSErrorPending () = false`). The model's GIC abstraction has no FIQ
source; secure FIQs to EL3 are assumed transparent to the thread (return to the same EL0 state). -/
theorem el_ne0_irq
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u) (w0 : BitVec 32)
    (hw : fetchWord? u u.regs._PC = some w0) (sc : FetchScopeF u)
    (hok : FormRunOkAt real inv u w0) (hnr : NonRaiserWord w0 = true)
    (hroute : RouteQuiet u.regs)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord), rec.exceptype = .Exception_IRQ ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧ s'.regs.PSTATE.EL = el ∧
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec u.regs._PC 0x80 u s' ∧
      (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get u.regs) = 0#1 → el ≠ 3#2) ∧
      s'.regs._PC.extractLsb' 7 2 = 1#2 := by
  obtain ⟨req, s0, hd, -⟩ := IsaWitness.Export.S3Interrupt.s3_partInterrupt inv u c acc H
  have hsame : Drive.Same u s0 := cycleDraws_same H.ready.cfg.debugOff hd
  have hUser0 : Debug.UserCtx s0 :=
    { el0 := hsame.1 ▸ H.ready.el0
      aarch64 := hsame.1 ▸ H.ready.aarch64
      aa64el0 := hsame.1 ▸ H.ready.aa64el0
      noAArch32Above := hsame.1 ▸ H.ready.noAArch32Above
      securityEncoding := hsame.1 ▸ H.ready.securityEncoding
      pmuCounters := hsame.1 ▸ H.ready.census.pmuCounters }
  have hOff0 : Debug.Off s0 := off_same H.ready.cfg.debugOff hsame
  obtain ⟨entryCfg, noNmi, noTme, ras⟩ := H.intCfg
  have hEdscr0 : (Register._EDSCR.get s0.regs).extractLsb' 0 6 ∈
      ([1#6, 2#6] : List (BitVec 6)) := by
    rw [hsame.1]
    exact hSync.edscrOk_of_off u H.ready.cfg.debugOff
  rcases hInt.takePendingInterrupts_transported_arch s0 req hUser0 hOff0
      (hsame.1 ▸ entryCfg) (hsame.1 ▸ noNmi) (hsame.1 ▸ noTme) (hsame.1 ▸ ras) hEdscr0 with
    ⟨s1, htpi, -⟩ | ⟨t, -, -, -, htpi, -⟩
  · obtain ⟨t, htop, -, h0⟩ := body_of_poll I hI H hCfg wr hS w0 hw sc hok hnr hd htpi
    rw [htop] at hrun
    cases hrun
    exact absurd h0 hel
  · have hcatch :=
      interruptCatch_taken req (do resetCheck; (userBody (real := real) : SailM Unit)) htpi
    have htop := IsaWitness.Cycle.Proof.S3V2Top.Leaves.topLevel_eq real u H.ready.cfg.debugOff
    rw [htop] at hrun
    simp only [bind, EStateM.bind, hd] at hrun
    simp only [bind, EStateM.bind] at hcatch
    rw [hcatch] at hrun
    cases hrun
    have hr0 : RouteQuiet s0.regs := hsame.1 ▸ hroute
    obtain ⟨el, rec, hK, hel', hElT, hrec0, hlow⟩ :=
      IsaWitness.Export.S3InterruptRoute.takePending_irq_of_route s0 req hUser0 hOff0
        (hsame.1 ▸ entryCfg) (hsame.1 ▸ noNmi) (hsame.1 ▸ noTme) hEdscr0 hr0 htpi
    have helNe : el ≠ 0#2 := by
      rcases hel' with rfl | rfl | rfl <;> decide
    have hrecU : Iesb.Receipt
        { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec u.regs._PC 0x80 u s' := by
      obtain ⟨q, d, hq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrec0
      refine ⟨q, d, ?_, ?_, h2, ?_, h4, h5, ?_, h7.trans hsame.2.1, h8.trans hsame.2.2.1⟩
      · exact hInt.reads_transport_same q el rec 0x80 helNe s0 u H.ready.aarch64 hsame.1 hq
      · rwa [hsame.1] at h1
      · rwa [hsame.1] at h3
      · rwa [hsame.1] at h6
    refine ⟨el, rec, hK, hel', hElT, hrecU, fun h => hlow (by rw [hsame.1]; exact h), ?_⟩
    rw [IsaWitness.Std.Exception.receiptBits81 hrecU (.inl rfl)]
    decide

end CertiFFI.Card.Rules.Release.Export.CardExitHcr
end
