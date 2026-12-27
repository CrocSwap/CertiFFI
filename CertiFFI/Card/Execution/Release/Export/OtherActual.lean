/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.PremisesApi
public import IsaWitness.Release.Export.OtherActualDefs
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.ActualRetry
public import IsaWitness.Release.Export.ActualFetch
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Cycle.Export.UserCycleParts
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

public noncomputable section
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.ActualEntry (fetch_regs interrupt_regs)
open IsaWitness.Release.Export.ActualRetry (noTargetRetry_projection)
open IsaWitness.Release.Export.Faults (OtherFormRegs ReachedError)
open IsaWitness.Release.Export.Proof (projRegs_of_execForm)
open IsaWitness.Release
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Release.Export.ActualEntry
open IsaWitness.Release.Export.ActualRetry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User OSWitness.Deploy.Execution.Proof
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

/-- Interrupts, fetch failures and targetless retries preserve the projection. -/
theorem cycleCases
    [IsaWitness.ModelIface.ModelFacts.ForArch]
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
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.UserBti.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s result : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (hCfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc) (hS : S3RunScope real @LandScopeQ357S inv s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () result)
    (nz : result.regs.PSTATE.EL ≠ 0#2) :
    projRegs result = projRegs s ∨ ReachedError real inv s result := by
  have H := l1CycleStart357S_toS3HypFullG start
  have hoff := H.ready.cfg.debugOff
  have hP : PrimNoSee := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
    IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
  have hClean := canonSeeClean_of_fullData fullInstance rfl
  have hDraws : ∀ (f : Form) (W : FormWitness f), fullInventory f = some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe := by
    intro f W hW cs hcs x
    unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hW
    split at hW
    · rename_i d hd; cases hW; exact (fullInstance.valid f d hd).drawsSafe_ok cs hcs real x
    · cases hW
  have same {t : State} (h : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
      result = t := (EStateM.Result.ok.inj (hc.symm.trans h)).2
  obtain ⟨req, s0, hdraws, _⟩ := facts.s3_partInterrupt inv s c acc H
  rcases interrupt_regs H hdraws with ⟨t, caught, eq⟩ | ⟨s1, htpi⟩
  · left
    refine (congrArg projRegs (same (t := t) ?_)).trans eq
    rw [leaves.topLevel_eq real s hoff]
    simp only [bind, EStateM.bind, hdraws]
    exact caught _
  · -- no interrupt: the user body
    obtain ⟨s2, drawn, s3, s4, hreset, hpre, hfa⟩ := facts.s3_partPrefix inv s c acc H req s0 s1
        hdraws
        htpi
    have hreach : ReachFetch s s4 drawn := ⟨req, s0, s1, s2, s3, hdraws, htpi, hreset, hpre, hfa⟩
    obtain ⟨hfetch, hnoOk⟩ := facts.s3_partFetch inv s c acc H s4 drawn hreach
    rcases hfetch with ⟨alt, halt, pa, a, g, p, sF, sF0, hout, hF,
        hF0⟩ | ⟨tE, t, cls, hF, hexc, hend, hed, hcls⟩
    · -- the fetch returns a word
      obtain ⟨w, hw⟩ : ∃ w, w = altWord s c alt pa := ⟨_, rfl⟩
      rw [← hw] at hF hF0
      obtain ⟨d0, hclass0⟩ := classify_of_word inv w (hw ▸ H.classified alt halt pa a g p hout)
        (hw ▸ H.witnessed alt halt pa a g p hout)
      obtain ⟨sX, hmid⟩ := facts.s3_partMid inv s c acc H s4 drawn w sF hreach hF
      have hexec : ReachExec s sF sX drawn w := ⟨s4, hreach, hF, hmid⟩
      obtain ⟨hUR0, hnoHalt0, hCER0, hMem0⟩ := facts.s3_partReadyExec inv s c acc H sF sX drawn w d0
          hexec
          hclass0
      obtain ⟨c0, hc0, hctx0, hDE0⟩ := s3_decodeExecute_of_classify real inv w d0 hclass0 sX hUR0
          hnoHalt0
      -- Resolve direct execution vs 1-step SEE retry into a single executing form (d, cs, sExec)
      apply Classical.byContradiction
      intro hbad
      apply hbad
      have hResolved : ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields) (sExec : State),
          ExecForm real inv w sX sExec d cs ∧
          d.witness.spec.encode d.fields = w ∧
          UserReady d.form sExec ∧ CycleExecReady sExec ∧ Mem.Store.MemPremises sExec ∧
          (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = (cs.prog real d.fields).run
              sExec ∧
          (∀ e tE, (cs.prog real d.fields).run sExec = .error (.User e) tE → IsSEE e = false) := by
        by_cases hsee0 : ∃ e s1, (c0.prog real d0.fields).run sX = .error (.User e) s1 ∧ IsSEE e =
            true
        · obtain ⟨e, s1, hrun0, hisSee⟩ := hsee0
          have hfirst : (__DecodeA64 (real := real) (BitVec.toNat sX.regs._PC) w : SailM Unit) sX =
              .error (.User e) s1 := by
            rw [s7_classify_decode_agrees inv w d0 hclass0 c0 hc0 real (BitVec.toNat sX.regs._PC) sX
                hUR0 hctx0]
            exact hrun0
          have closeTail (hn : classifyAbove inv (Register.SEE.get s1.regs) w = none)
              (halt1 : Halted () s1 = .ok false s1) (tail : RetryTailV2 real w s1) : False := by
            obtain ⟨hExec, _, ha64, _⟩ := facts.reachExec_execInv H hexec
            have hI := facts.seeRetryInv_of_link H.invCanon
              (facts.drawsSafe_s3_free inv s c acc H) hclass0 hc0 hctx0 hrun0 hisSee
                  hExec
            obtain ⟨e', tE, t, hd, hr, hed, hh⟩ := leaves.retryRun real drawn ha64 hI tail
            have he := (decodeExecute_retry_eq real w sX s1 e hnoHalt0 hfirst hisSee halt1).trans hd
            have hbody : (do
                let pc ← userFetchAddr
                let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
                userMid fetched.1 fetched.2
                (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
                (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e') tE := by
              simp only [bind, EStateM.bind, hfa, hF, hmid, he]
            have endEq : result = t := by
              apply same
              rcases hh with hh | ⟨rfl, hend⟩
              · exact topLevel_of_body_taken real s hoff hdraws htpi hreset (userBody_err_err real
                  hpre hbody hh)
              · exact topLevel_of_body real s hoff hdraws htpi hreset
                  (userBody_err real hpre hbody (execHandler_taken drawn tE) hend)
            subst t
            apply hbad
            left
            exact noTargetRetry_projection (real := real) hCL hS4 hP hClean hDraws H
              ⟨sF,sX,drawn,w,d0,c0,e,s1,e',tE,hexec,hclass0,hc0,hctx0,hrun0,
                hisSee,hn,halt1,tail,hd,he,hr⟩ nz
          rcases facts.s3_partSeeRetryV2_proved real inv s c acc H wr sF sX drawn w d0
              hexec hclass0 c0 hc0 hctx0 e s1 hrun0
              hisSee with
            ⟨d, cs, hclAbove, hcs, hctx, hUR, hnoHalt1, hCER, hMem, hA64, hnoSee⟩ | hB | hC
          case inr.inl => exact (closeTail hB.1 hB.2.1 (.inl hB.2.2.2.2)).elim
          case inr.inr => exact (closeTail hC.2.1 hC.2.2.1 (.inr ⟨hC.1, hC.2.2.2.2.2⟩)).elim
          exact ⟨d, cs, s1,
            ⟨hcs, hctx, Or.inr ⟨d0, c0, e, hclass0, hc0, hctx0, hrun0, hisSee, hclAbove,
                hUR.seeGe⟩⟩,
            classifyAbove_sound inv (Register.SEE.get s1.regs) w d hclAbove, hUR, hCER, hMem,
            (decodeExecute_retry_eq real w sX s1 e hnoHalt0 hfirst hisSee hnoHalt1).trans hA64,
                hnoSee⟩
        · have hnoSee0 : ∀ e tE, (c0.prog real d0.fields).run sX = .error (.User e) tE → IsSEE e =
            false := by
            intro e tE hr
            cases hs : IsSEE e with
            | false => rfl
            | true => exact absurd ⟨e, tE, hr, hs⟩ hsee0
          exact ⟨d0, c0, sX, ⟨hc0, hctx0, Or.inl ⟨hclass0, rfl⟩⟩,
            s7_classify_sound inv w d0 hclass0, hUR0, hCER0, hMem0, hDE0 hnoSee0, hnoSee0⟩
      obtain ⟨d, cs, sExec, hForm, henc, hUR, hCER, hMem, hDE', hnoSeeAll⟩ := hResolved
      -- the body up to the program
      have hpreProg : ∀ r, (cs.prog real d.fields).run sExec = r →
          (do
            let pc ← userFetchAddr
            let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
            userMid fetched.1 fetched.2
            (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
            (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 =
            (do (fun _ => r : SailM Unit); (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) sX := by
        intro r hr
        simp only [bind, EStateM.bind, hfa, hF]
        simp only [hmid, hDE', hr]
      have args := hS sF sX sExec drawn w d cs hexec hForm
      have ho := IsaWitness.Cycle.Export.RunScoped.runScoped real inv s c acc H hCfg
        sF sX sExec drawn w d cs hexec hForm args
      have pre := projRegs_of_execForm hCL hS4 hP hClean hDraws H hexec hForm
      have aux : (∃ t, (cs.prog real d.fields).run sExec = .ok () t ∧ ExecW sX t) ∨
          (∃ e t, (cs.prog real d.fields).run sExec = .error (.User e) t ∧ AllowedExc e ∧
            (if IsExceptionTaken e then (t.regs.PSTATE.EL = 0#2 → ExecW sX t) else ExecW sX t)) :=
                by
        revert ho
        rcases (cs.prog real d.fields).run sExec with ⟨_, t⟩ | ⟨e,t⟩
        · exact fun h => Or.inl ⟨t,rfl,h⟩
        · cases e with
          | User e => exact fun h => Or.inr ⟨e,t,rfl,h⟩
          | _ => exact fun h => h.elim
      rcases aux with ⟨sR, hrun, hW⟩ | ⟨e, tE, hrun, hkind, hW⟩
      · obtain ⟨step, ns⟩ := (cycleExecReady_iff sR).1 hW.1
        obtain ⟨sP,t,hpmu,hend,hpost,hel,hed⟩ := leaves.retire_of_ready sR step ns step.user.el0
            (thisInstrA64_iff.1 hW.2.1.2) hW.2.2.2.1
        apply False.elim
        apply nz
        refine (congrArg (fun y : State => y.regs.PSTATE.EL) (same (t := t) ?_)).trans hel
        refine topLevel_of_body real s hoff hdraws htpi hreset (userBody_ok real hpre ?_ hend)
        rw [hpreProg _ hrun]
        simp only [bind, EStateM.bind, hpmu]
      · -- the program raises
        have hnoSee := hnoSeeAll e tE hrun
        have hbody : (do
            let pc ← userFetchAddr
            let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
            userMid fetched.1 fetched.2
            (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
            (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e) tE := by
          rw [hpreProg _ hrun]
          simp only [bind, EStateM.bind]
        by_cases hu : (IsUNDEFINED e || IsUNPREDICTABLE e) = true
        · have nt : IsExceptionTaken e = false := by cases e <;> first | rfl | contradiction
          simp only [nt, Bool.false_eq_true, ite_false] at hW
          obtain ⟨t,hh,_,eq⟩ := undefined_projection hW drawn.1 drawn.2 e hu
          have et := same (topLevel_of_body_taken real s hoff hdraws htpi hreset
            (userBody_err_err real hpre hbody hh))
          exact .inr ⟨sF, sX, drawn, w, sExec, d, cs, tE, hexec, hForm, args, pre,
            .inl ⟨e, hrun, hu, hW, (congrArg projRegs et).trans eq⟩⟩
        · have htk : e = .Error_ExceptionTaken () := taken_of_kind e hkind hnoSee hu
          subst htk
          by_cases hel0 : tE.regs.PSTATE.EL = 0#2
          · simp only [IsExceptionTaken, ite_true] at hW
            obtain ⟨t,hend,hpost,hel,hed⟩ := (earlyEndDone_iff tE).1
                (leaves.earlyEndDone_of_execW (hW
                hel0)).2
            have et := same (topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend))
            exact absurd (et ▸ hel) nz
          · obtain ⟨t, _, _, hend, _⟩ :=
              s3_partTaken_bound_finalV2 real inv s c acc H hCfg sF sX sExec drawn w d cs
                hexec hForm args tE hrun hel0
            have et := same (topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1))
            subst t
            exact .inr ⟨sF, sX, drawn, w, sExec, d, cs, tE, hexec, hForm, args, pre,
              .inr ⟨hrun, hel0, hend⟩⟩
    · -- the fetch takes an exception
      have hbody : (do
          let pc ← userFetchAddr
          let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
          userMid fetched.1 fetched.2
          (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
          (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User (.Error_ExceptionTaken
              ())) tE := by
        simp only [bind, EStateM.bind, hfa, hF]
      have et := same (topLevel_of_body real s hoff hdraws htpi hreset
        (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1))
      subst t
      left
      exact fetch_regs H hreach hF hend nz

/-- Non-SVC projection from the actual cycle, with per-form register proofs. -/
theorem otherCycle_actual
    [IsaWitness.ModelIface.ModelFacts.ForArch]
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
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.UserBti.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s result : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (hCfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc) (hS : S3RunScope real @LandScopeQ357S inv s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () result)
    (nz : result.regs.PSTATE.EL ≠ 0#2) (localRegs : OtherFormRegs real inv s) :
    projRegs result = projRegs s := by
  rcases cycleCases hCL hS4 start hCfg wr hS hc nz with eq |
    ⟨f, x, dr, w, r, d, cs, u, reach, form, args, pre, err⟩
  · exact eq
  have reg := localRegs f x dr w r d cs reach form args u
  rcases err with ⟨e, run, kind, hw, eq⟩ | ⟨run, hel, finish⟩
  · exact eq.trans ((reg.1 e run kind hw).trans pre)
  obtain ⟨ready, eq⟩ := reg.2 run hel
  exact (entryEnd_regs finish ready hel).1.trans (eq.trans pre)

end CertiFFI.Card.Execution.Release.Export.Faults
