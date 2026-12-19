/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.RetryOutcome
public import IsaWitness.ModelIface.Step.Interface.S3Undef

/-! # User L2 (M10) No-target retry tails, including the two hint words. -/

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.Leak.L3A
open IsaWitness.ModelIface.Step.Export.UserCycleEvents
set_option autoImplicit false

abbrev QuietDelta (s t : State) : Prop :=
  EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []

structure TailEntry : Prop where
  bti : ∀ u : State, CycleExecReady u → ExecFrame u.regs →
    ∃ b, AArch64_BranchTargetException (pcBits u) u =
      .error (.User (.Error_ExceptionTaken ())) b ∧ StepInt.CycleEpilogueReady b ∧ QuietDelta u b
  undef : ∀ u t : State, CycleExecReady u → ExecFrame u.regs → ∀ enc w,
    execHandler enc w (.Error_Undefined ()) u = .error (.User (.Error_ExceptionTaken ())) t →
      QuietDelta u t

private theorem retry_exception {w : BitVec 32} {drawn : __InstrEnc × BitVec 32}
    {x b t : State} (last : RetryEndV2 w drawn (.Error_ExceptionTaken ()) x b t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : SyncEnd b t ∧ b.regs.PSTATE.EL ≠ 0#2 := by
  rcases last with ⟨bad, _⟩ | ⟨_, ⟨_, _, _, bad⟩ | ⟨_, _, sync⟩⟩
  · cases bad
  · exact absurd bad nz
  · exact ⟨sync, fun h => nz (sync.2.1.elPreserved.trans h)⟩

variable [IsaWitness.ModelIface.Step.StepFacts]
  [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]

theorem retryEod_noDataV3 (entry : TailEntry) {u : State}
    (ready : CycleExecReady u) (frame : ExecFrame u.regs) :
    __ArmCertEndOfDecode () u = .ok () u ∨
    ∃ b, __ArmCertEndOfDecode () u = .error (.User (.Error_ExceptionTaken ())) b ∧
      ∀ t, SyncEnd b t → QuietDelta u t := by
  have usr := ready.1.user
  cases hb : featureAt u.regs .FEAT_BTI
  · exact .inl (hEod.eod_off u hb)
  rw [hEod.eod_on_btc u hb usr.aarch64 usr.aa64el0,
    hEod.btc_run u hb usr.aarch64 usr.aa64el0]
  split
  · rw [hEod.bteAt_run]
    obtain ⟨b, tr, ep, nd⟩ := entry.bti u ready frame
    exact .inr ⟨b, tr, fun t sync => noDataV3_trans nd (syncEnd_noDataV3 sync ep)⟩
  · exact .inl rfl

theorem noTargetRetry_noDataV3 [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc) (wr : WitnessedRetry inv s c acc)
    (fetchOnly : ∀ drawn b f w, ReachFetch s b drawn →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) b = .ok (.__A64, w) f →
      QuietDelta b f)
    (entry : TailEntry) (h : NoTargetRetryV2 real inv s t) (nz : t.regs.PSTATE.EL ≠ 0#2) :
    QuietDelta s t := by
  obtain ⟨f,x,drawn,w,d,cs,e,r,e',b,reach,cl,hc,ctx,err,see,_,_,tailCase,failed,_,last⟩ := h
  have hr : ExecInvW [.bInt .SEE] x r :=
    hF.seeRetryInv_of_link H.invCanon (hF.drawsSafe_s3_free _ _ _ _ H) cl hc ctx err see
      (hF.reachExec_execInv H reach).1
  have pre := (retry_noDataV3 H wr reach cl hc ctx err see
    (fun u => fetchOnly drawn u f w)).1
  refine noDataV3_trans pre ?_
  rcases tailCase with un | ⟨_,hint⟩
  · rw [un] at failed
    rcases retryEod_noDataV3 entry hr.1.1.1 hr.1.1.2.1 with ok | ⟨u, bad, post⟩
    · simp only [bind, EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_Undefined ())) r = _ at failed
      cases failed
      rcases last with ⟨_, handler, _⟩ | ⟨bad, _⟩
      · exact entry.undef _ _ hr.1.1.1 hr.1.1.2.1 _ _ handler
      · cases bad
    · simp only [bind, EStateM.bind, bad] at failed
      cases failed
      exact post t (retry_exception last nz).1
  · rw [hint] at failed
    let v := BtiStep.bumpsState [4018] {r with regs := Register.SEE.set 104 r.regs}
    have hi : CycleExecReady v :=
      hU.see_same_ready (s := {r with regs := Register.SEE.set 104 r.regs})
        rfl rfl rfl rfl (hU.see_ready 104 hr.1.1.1)
    rcases retryEod_noDataV3 entry hi hr.1.1.2.1 with ok | ⟨u, bad, post⟩
    · dsimp only [v] at ok
      simp only [EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_ExceptionTaken ())) v = _
        at failed
      dsimp only [v] at failed
      cases failed
      exact absurd hi.1.user.el0 (retry_exception last nz).2
    · dsimp only [v] at bad
      simp only [EStateM.bind, bad] at failed
      cases failed
      exact noDataV3_trans (u := v) (noDataV3_of_events_eq rfl)
        (post t (retry_exception last nz).1)

end CertiFFI.Card.Execution.Release.Export.Retry
