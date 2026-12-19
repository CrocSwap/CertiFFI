/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.OtherCycleRegs
public import IsaWitness.Release.Export.UserBtiEntry

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
namespace CertiFFI.Card.Execution.Release.Export.ActualRetry
set_option autoImplicit false

private theorem retry_exception {w : BitVec 32} {drawn : __InstrEnc × BitVec 32}
    {x b t : State} (last : RetryEndV2 w drawn (.Error_ExceptionTaken ()) x b t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : SyncEnd b t ∧ b.regs.PSTATE.EL ≠ 0#2 := by
  rcases last with ⟨bad, _⟩ | ⟨_, ⟨_, _, _, bad⟩ | ⟨_, _, sync⟩⟩
  · cases bad
  · exact absurd bad nz
  · exact ⟨sync, fun h => nz (sync.2.1.elPreserved.trans h)⟩

variable
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hB : IsaWitness.ModelIface.Step.UserBti.Facts]
    [hSE : IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]

omit hEod in
private theorem bti_projection (s : State) (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    (it : Register.ShouldAdvanceIT.get s.regs = false) (va : BitVec 52) :
    ∃ t, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ∀ u, SyncEnd t u → projRegs u = projRegs s := by
  have user := ready.1.user
  obtain ⟨el, rec, entry, t, lvl, ty, same, ctx, quiet, take, run, ht, hr, _, _, spe, ss⟩ :=
    hB.bti_take va s ready frame.1.1 frame.1.2.1 frame.2 it
  have receipt := hRT.receipt_transport_nil el rec s.regs._PC 0 lvl s entry t
    user.aarch64 same.1 same.2.1 same.2.2.1 hr
  have he : ExceptionOutcomeFrom [] .otherSync s t := by
    exact ⟨el, rec, s.regs._PC, 0, lvl.elim .inl (fun h => .inr (.inl h)),
      by rw [ty]; rfl, ht, receipt, fun h => by rw [ty] at h; cases h⟩
  have saved : t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC := by
    obtain ⟨_, _, _, ret, _⟩ := hr
    rw [ht, ret]
  have proj := projRegs_of_retryEntry user.el0 user.aarch64 he rfl
    (fun i => by rw [hV.low el rec s.regs._PC 0 entry ctx quiet _ t take i, same.1]) saved
  have nz : t.regs.PSTATE.EL ≠ 0#2 := by rw [ht]; rcases lvl with rfl | rfl <;> decide
  exact ⟨t, run, fun u sync => (hSE.projRegs_of_syncEnd sync spe ss nz).1.trans proj⟩

theorem retryEod_projection {u : State}
    (ready : CycleExecReady u) (frame : ExecFrame u.regs)
    (it : Register.ShouldAdvanceIT.get u.regs = false) :
    __ArmCertEndOfDecode () u = .ok () u ∨
    ∃ b, __ArmCertEndOfDecode () u = .error (.User (.Error_ExceptionTaken ())) b ∧
      ∀ t, SyncEnd b t → projRegs t = projRegs u := by
  have usr := ready.1.user
  cases hb : featureAt u.regs .FEAT_BTI
  · exact .inl (hEod.eod_off u hb)
  rw [hEod.eod_on_btc u hb usr.aarch64 usr.aa64el0,
    hEod.btc_run u hb usr.aarch64 usr.aa64el0]
  split
  · rw [hEod.bteAt_run]
    exact .inr (bti_projection u ready frame it (pcBits u))
  · exact .inl rfl

theorem noTargetRetry_projection [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean canon)
    (hDraws : ∀ (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG canon inv s c acc)
    (h : NoTargetRetryV2 real inv s t) (nz : t.regs.PSTATE.EL ≠ 0#2) :
    projRegs t = projRegs s := by
  obtain ⟨f,x,drawn,w,d,cs,e,r,e',b,reach,cl,hc,ctx,err,see,_,_,tailCase,failed,_,last⟩ := h
  have hr : ExecInvW [.bInt .SEE] x r :=
    hF.seeRetryInv_of_link H.invCanon (hF.drawsSafe_s3_free _ _ _ _ H) cl hc ctx err see
      (hF.reachExec_execInv H reach).1
  have same := (seeRaised_projection hP hClean hDraws H.toS3HypG (d := d) hc err see).1.trans
    (projRegs_of_reachExec hCL hS4 H reach)
  suffices projRegs t = projRegs r from this.trans same
  have it := hr.1.1.2.2.2.1
  rcases tailCase with un | ⟨_,hint⟩
  · rw [un] at failed
    rcases retryEod_projection hr.1.1.1 hr.1.1.2.1 it with ok | ⟨u, bad, post⟩
    · simp only [bind, EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_Undefined ())) r = _ at failed
      cases failed
      rcases last with ⟨_, handler, _⟩ | ⟨bad, _⟩
      · obtain ⟨_, tr, _, eq⟩ :=
          undefined_projection hr.1.1 drawn.1 drawn.2 (.Error_Undefined ()) rfl
        cases handler.symm.trans tr
        exact eq
      · cases bad
    · simp only [bind, EStateM.bind, bad] at failed
      cases failed
      exact post t (retry_exception last nz).1
  · rw [hint] at failed
    let v := BtiStep.bumpsState [4018] {r with regs := Register.SEE.set 104 r.regs}
    have hi : CycleExecReady v :=
      hU.see_same_ready (s := {r with regs := Register.SEE.set 104 r.regs})
        rfl rfl rfl rfl (hU.see_ready 104 hr.1.1.1)
    rcases retryEod_projection hi hr.1.1.2.1 it with ok | ⟨u, bad, post⟩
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
      exact (post t (retry_exception last nz).1).trans (show projRegs v = projRegs r from rfl)

end CertiFFI.Card.Execution.Release.Export.ActualRetry
