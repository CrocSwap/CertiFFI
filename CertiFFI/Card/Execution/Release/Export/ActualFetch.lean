/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.OtherCycleRegs
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.S3InterruptMain
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.S3Fetch
public import IsaWitness.ModelIface.Arch.Export.UserEntryVlow

/-! Recover the saved PC and vector lanes from the actual failing fetch. -/
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Card.Execution.Release.Export.ActualEntry
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Translate
open IsaWitness.ModelIface.Arch.S3Fetch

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

private theorem resetCheck_eq {s1 s2 : State} (hbtt : BttNotReset s1.regs)
    (hr : resetCheck s1 = .ok () s2) : s2 = s1 := by
  unfold resetCheck at hr
  have hne : (s1.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    cases h : s1.regs.Branchtypetaken <;> first | rfl | exact absurd h hbtt
  simp only [bind, EStateM.bind, PreSail.readReg_apply, readReg, Register.Branchtypetaken,
    hne, Bool.false_eq_true, ite_false, pure, EStateM.pure] at hr
  exact (EStateM.Result.ok.inj hr).2.symm

private theorem userPrefix_eq [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {s2 s3 : State} {drawn : __InstrEnc × BitVec 32} (hz : EdesrZero s2.regs)
    (hp : userPrefix s2 = .ok drawn s3) : s3 = setReg pipeReg () s2 := by
  have hedscr : EDSCR_read () s2 = .ok (Exception.edscrB s2.regs) s2 := rfl
  have hpw := hF.pipeWrite_run s2
  have hz' : Register.EDESR.get (setReg pipeReg () s2).regs = 0#32 := hz
  have hisz : (!IsZero (Register.EDESR.get (setReg pipeReg () s2).regs)) = false := by
    rw [hz']; decide
  unfold userPrefix at hp
  simp only [bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, PreSail.undefined_bitvector_at,
    get, getThe, MonadStateOf.get, EStateM.get, hedscr, hpw, PreSail.readReg_apply,
    readReg, hisz, Bool.false_eq_true, ite_false, pure, EStateM.pure] at hp
  exact (EStateM.Result.ok.inj hp).2.symm

private theorem userFetchAddr_eq [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {s3 s4 : State} {addr : BitVec 64} (ha64 : s3.regs.PSTATE.nRW = 0#1)
    (ha : userFetchAddr s3 = .ok addr s4) :
    s4 = setReg Register.ShouldAdvanceSS true (setReg Register.ShouldAdvanceIT false s3) := by
  unfold userFetchAddr at ha
  have hb : ((s3.regs.PSTATE.nRW == 1#1) = true) = False := by simp [ha64]
  simp only [bind, EStateM.bind, PreSail.readReg_apply, readReg, Register.PSTATE,
    pure, EStateM.pure, hb, ite_false, writeReg, PreSail.writeReg,
    hF.thisInstrAddr64_run] at ha
  exact (EStateM.Result.ok.inj ha).2.symm
section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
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


variable
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]

theorem fetch_regs
    [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [hInt : IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [hSync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon inv : InventoryWitnesses} {s s4 u t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : S3HypFullG canon inv s c acc) (hreach : ReachFetch s s4 drawn)
    (run : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
      .error (.User (.Error_ExceptionTaken ())) u)
    (finish : SyncEnd u t) (nz : t.regs.PSTATE.EL ≠ 0#2) :
    projRegs t = projRegs s := by
  have pre := Translation.projRegs_of_reachFetch H.toS3HypG hreach
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hreach
  have hSame0 : Drive.Same s s0 := cycleDraws_same H.ready.cfg.debugOff hdraws
  have hUser0 : Debug.UserCtx s0 :=
    { el0 := hSame0.1 ▸ H.ready.el0
      aarch64 := hSame0.1 ▸ H.ready.aarch64
      aa64el0 := hSame0.1 ▸ H.ready.aa64el0
      noAArch32Above := hSame0.1 ▸ H.ready.noAArch32Above
      securityEncoding := hSame0.1 ▸ H.ready.securityEncoding
      pmuCounters := hSame0.1 ▸ H.ready.census.pmuCounters }
  have hOff0 : Debug.Off s0 := off_same H.ready.cfg.debugOff hSame0
  obtain ⟨entryCfg, noNmi, noTme, ras⟩ := H.intCfg
  have hEdscrS : EdscrOk s := hSync.edscrOk_of_off s H.ready.cfg.debugOff
  have hEdscr0 : (Register._EDSCR.get s0.regs).extractLsb' 0 6 ∈
      ([1#6, 2#6] : List (BitVec 6)) := by
    rw [hSame0.1]; exact hEdscrS
  have hSame01 : Drive.Same s0 s1 := by
    rcases hInt.takePendingInterrupts_transported_arch s0 req hUser0 hOff0
        (hSame0.1 ▸ entryCfg) (hSame0.1 ▸ noNmi) (hSame0.1 ▸ noTme) (hSame0.1 ▸ ras) hEdscr0 with
      ⟨t, ht, hst⟩ | ⟨t, _, _, _, ht, _⟩
    · have heq : s1 = t := (EStateM.Result.ok.inj (hpend.symm.trans ht)).2
      exact heq ▸ hst
    · rw [hpend] at ht; cases ht
  have hSame1 : Drive.Same s s1 := same_trans hSame0 hSame01
  have hs2 : s2 = s1 := resetCheck_eq (hSame1.1 ▸ H.hnoReset) hreset
  subst s2
  have hs3 : s3 = setReg pipeReg () s1 :=
    userPrefix_eq (hSame1.1 ▸ H.ready.cfg.cycleReady.edesrZero) hpref
  have hs4 : s4 = setReg Register.ShouldAdvanceSS true (setReg Register.ShouldAdvanceIT false s3) :=
    userFetchAddr_eq
      (by rw [hs3]; change s1.regs.PSTATE.nRW = 0#1; rw [hSame1.1]; exact H.ready.aarch64) haddr
  obtain ⟨vEdscr, hRegs4⟩ : ∃ v : BitVec 32, s4.regs = (setReg Register.ShouldAdvanceSS true
      (setReg Register.ShouldAdvanceIT false (setReg Register._EDSCR v s))).regs :=
    ⟨_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1, by
      rw [hs4, hs3]; simp only [pipeReg, hSame1.1]⟩
  have hMem4 : s4.mem = s.mem := by rw [hs4, hs3]; exact hSame1.2.1
  have hPC : s4.regs._PC = s.regs._PC := by rw [hRegs4]; rfl
  have hCfg : ∀ va, cfgAt s4 va = cfgAt s va := fun va => hF.cfgAt_pref s s4 vEdscr va hRegs4
  have hFW : ∀ va, fetchWord? s4 va = fetchWord? s va :=
    fun va => hF.fetchWord_pref s s4 vEdscr va hRegs4 hMem4
  have hPS4 : s4.regs.PSTATE = s.regs.PSTATE := by rw [hRegs4]; rfl
  have hFI4 : s4.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hRegs4]; rfl
  have hB64 : s4.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 := by rw [hRegs4]; rfl
  have hBInt : s4.regs.bank_Int = s.regs.bank_Int := by rw [hRegs4]; rfl
  have hBBool : s4.regs.bank_Bool = s.regs.bank_Bool := by rw [hRegs4]; rfl
  have hFeat4 : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by
    unfold featureAt; rw [hFI4]
  have hUser4 : Debug.UserCtx s4 :=
    { el0 := by rw [hPS4]; exact H.ready.el0
      aarch64 := by rw [hPS4]; exact H.ready.aarch64
      aa64el0 := by rw [hFeat4]; exact H.ready.aa64el0
      noAArch32Above := ⟨by rw [hFeat4]; exact H.ready.noAArch32Above.1,
        by rw [hFeat4]; exact H.ready.noAArch32Above.2.1,
        by rw [hFeat4]; exact H.ready.noAArch32Above.2.2⟩
      securityEncoding := fun h => by rw [hFeat4, H.nonSecure.1] at h; cases h
      pmuCounters := by
        simpa only [PmuCountersWellFormed, Register.NUM_PMU_COUNTERS, Regs.ref_Int, hBInt]
          using H.ready.census.pmuCounters }
  have hHalted4 : haltedAt s4.regs = false := by
    have h1 := hF.pipeHalted s1 (by
      have h := hF.haltedAt_of_off H.ready.cfg.debugOff
      rwa [← hSame1.1] at h)
    have h2 : haltedAt s4.regs = haltedAt (setReg pipeReg () s1).regs := by
      rw [hs4, hs3]; rfl
    exact h2.trans h1
  have hMdscr4 : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s4.regs) = 0#1 := by
    simpa only [Register.MDSCR_EL1, Regs.ref_BitVec_64, hB64] using H.ready.cfg.debugOff.mdscr.1
  have hSpeIdle4 : Register.SPESampleInFlight.get s4.regs = false := by
    simpa only [Register.SPESampleInFlight, Regs.ref_Bool, hBBool]
      using H.ready.cfg.debugOff.speIdle
  have hQuiet4 : CatchQuiet s4 := by
    change (s4.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
    rw [hB64]; exact H.ready.cfg.catchQuiet
  have hSync4 : CycleSynchronousEntryConfig s4.regs := by
    have hl := H.syncCfg.1
    exact ⟨⟨by rw [hFeat4]; exact hl.1, by rw [hFeat4]; exact hl.2.1,
      ⟨by rw [hFeat4]; exact hl.2.2.1.1, by rw [hFeat4]; exact hl.2.2.1.2.1,
       by rw [hFeat4]; exact hl.2.2.1.2.2⟩,
      by rw [hFeat4]; exact hl.2.2.2.1, by rw [hFeat4]; exact hl.2.2.2.2.1,
      by rw [hFeat4]; exact hl.2.2.2.2.2.1, by rw [hFeat4]; exact hl.2.2.2.2.2.2.1,
      by rw [hFeat4]; exact hl.2.2.2.2.2.2.2.1,
      by simpa only [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hBInt, hFeat4] using hl.2.2.2.2.2.2.2.2⟩,
      by rw [hFeat4]; exact H.syncCfg.2.1,
      by rw [hFeat4]; exact H.syncCfg.2.2⟩
  have hSec4 : NonSecureCycle s4.regs :=
    ⟨by rw [hFeat4]; exact H.nonSecure.1,
     by simpa only [Regime.haveEL, hFeat4] using H.nonSecure.2.1,
     by simpa only [Register.SCR_EL3, Regs.ref_BitVec_64, hB64] using H.nonSecure.2.2⟩
  have hIT4 : Register.ShouldAdvanceIT.get s4.regs = false := by
    rw [hRegs4]; rfl
  have done {cls : ExceptionClass} {v : State}
      (failed : (__FetchInstr s4.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .error (.User (.Error_ExceptionTaken ())) v)
      (outcome : ExceptionOutcomeFrom fetchEntryFp cls s4 v)
      (post : FetchEntryPost s4 v)
      (cut : ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
        fetchEntryFp.restore s4.regs entry.regs = s4.regs ∧
        Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
        AArch64_TakeException el rec s4.regs._PC 0 entry =
          .error (.User (.Error_ExceptionTaken ())) v) : projRegs t = projRegs s := by
    rw [hPC] at failed
    cases run.symm.trans failed
    obtain ⟨entry, el, rec, regs, ctx, quiet, taken⟩ := cut
    have obs := (EntryIesbObserved.Facts.takeException_observed el rec _ _ entry ctx quiet).2
      _ _ taken
    obtain ⟨_, _, _, saved, _, ps, _⟩ := obs.2
    have ht : u.regs.PSTATE.EL = el := by
      simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
    have z (i : Fin 32) := z_of_restore i (noZ_of_all fetchEntryFp (by decide) i) regs
    have low := takeException_vlow_iesb _ rec _ _ entry ctx quiet _ _ taken
    have ne : u.regs.PSTATE.EL ≠ 0#2 := finish.2.1.elPreserved ▸ nz
    exact (Entry.projRegs_of_retryEntry_end hUser4.el0 hUser4.aarch64 outcome (by decide)
      (fun i => by rw [low i, z i]) (by rw [ht, saved]) finish ⟨post.1, post.2.1⟩ ne).1.trans pre
  have hScopeT : FetchScopeF s → FetchScopeF s4 := fun sc => by
    rw [hs4, hs3]
    exact hF.fetchScopeF_ss _ true (hF.fetchScopeF_it _ false
      (hF.fetchScopeF_pipe s1 (hF.fetchScopeF_of_same hSame1 sc)))
  by_cases hal : s.regs._PC.toNat % 4 = 0
  · have hIn : InScope s s.regs._PC acc c := by cases H.tr <;> assumption
    have scope0 : FetchScopeF s :=
      ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
       ⟨acc, c, H.hacc, hIn⟩⟩
    have scope4 : FetchScopeF s4 := hScopeT scope0
    have hfa : accessOf acc true = fetchAccess := hF.ifetchAcc_access H.hacc
    have hmemOf : memOf s4 = memOf s := by unfold memOf; rw [hMem4]
    cases H.tr with
    | mapped inScope mp allOk =>
      have hlen := hF.singleAlt c (memOf s) (accessOf acc true) s.regs._PC H.noResidual
      obtain ⟨alt, halt⟩ :
          ∃ alt, (translate c (memOf s) (accessOf acc true) s.regs._PC).alts = [alt] := by
        cases hx : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts with
        | nil => rw [hx] at hlen; cases hlen
        | cons x l =>
          cases l with
          | nil => exact ⟨x, rfl⟩
          | cons y l => rw [hx] at hlen; simp at hlen
      have hmem' : alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts := by
        rw [halt]; simp
      obtain ⟨pa, a, g, p, hok, hmmio, -, hbacked⟩ := allOk alt hmem'
      have hokRes : okResult (translate c (memOf s) fetchAccess s.regs._PC) =
          some (pa, alt.update) := by
        rw [← hfa]; unfold okResult; rw [halt]
        rcases alt with ⟨o, u⟩; simp only at hok; subst hok; rfl
      have hw : fetchWord? s s.regs._PC = some (altWord s c alt pa) :=
        hF.fetchWord_readWordLE s _ c pa alt.update hIn.cfg hal hokRes hmmio hbacked
      have hw4 : fetchWord? s4 s4.regs._PC = some (altWord s c alt pa) := by
        rw [hFW, hPC]; exact hw
      obtain ⟨sF, hrun4⟩ := hF.s4_fetchInstr_mapped s4 scope4 _ hw4
      rw [hPC] at hrun4
      rw [hrun4] at run
      cases run
    | fault k lvl inScope mp allFault =>
      have hcfg4 : cfgAt s4 s4.regs._PC = some c := by rw [hCfg, hPC]; exact inScope.cfg
      have hall4 : ∀ alt ∈ (translate c (memOf s4) fetchAccess s4.regs._PC).alts,
          ∃ kind level, alt.outcome = .fault kind level := by
        rw [hmemOf, hPC, ← hfa]; exact fun alt hm => ⟨k, lvl, allFault alt hm⟩
      have hnoUpd4 : ∀ alt ∈ (translate c (memOf s4) fetchAccess s4.regs._PC).alts,
          ∀ k l, alt.outcome = .fault k l → alt.update = none := by
        rw [hmemOf, hPC, ← hfa]
        intro alt hm k' l' ho
        exact hF.faultNoUpdate c _ _ _ alt k' l' hm ho H.noResidual
      obtain ⟨_, failed, outcome, post, cut⟩ :=
        fetchFault_entry_cut s4 hUser4 hHalted4 hMdscr4 hSpeIdle4 hQuiet4
          ⟨scope4.1, scope4.2.1, scope4.2.2.1, scope4.2.2.2.1, scope4.2.2.2.2.1,
            scope4.2.2.2.2.2⟩ c hcfg4 hall4 hnoUpd4 hSync4 hSec4 hIT4
      exact done failed outcome post cut
  · obtain ⟨_, failed, outcome, post, cut⟩ :=
      fetchAlign_entry_cut s4 hUser4 hHalted4 hMdscr4 hSpeIdle4 hQuiet4
        (by rw [hPC]; exact hal) hSync4 hSec4 hIT4
    exact done failed outcome post cut

end

private theorem interruptCatch_taken (req : InterruptReq) (k : SailM Unit) {s0 t : State}
    (h : TakePendingInterrupts req s0 = .error (.User (.Error_ExceptionTaken ())) t) :
    interruptCatch req k s0 = .ok () t := by
  unfold interruptCatch
  simp only [sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, bind, EStateM.bind, h]
  rfl

theorem interrupt_regs
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
    [hInt : IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [hSync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon inv : InventoryWitnesses} {s s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {req : InterruptReq}
    (H : S3HypFullG canon inv s c acc) (hdraws : cycleDraws s = .ok req s0) :
    (∃ t, (∀ k, interruptCatch req k s0 = .ok () t) ∧ projRegs t = projRegs s) ∨
    ∃ s1, TakePendingInterrupts req s0 = .ok false s1 := by
  have hsame := cycleDraws_same H.ready.cfg.debugOff hdraws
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
    exact hSync.edscrOk_of_off s H.ready.cfg.debugOff
  rcases hInt.takePendingInterrupts_transported_arch s0 req hUser0 hOff0
      (hsame.1 ▸ entryCfg) (hsame.1 ▸ noNmi) (hsame.1 ▸ noTme) (hsame.1 ▸ ras) hEdscr0 with
    ⟨s1, htpi, _⟩ | ⟨t, el, rec, off, htpi, hkind, hel, helT, hrec0, hnoFar, hEdscrT⟩
  · exact Or.inr ⟨s1, htpi⟩
  · let cls := ExceptionClass.ofException rec.exceptype
    obtain ⟨entry, target, record, offset, ctx, quiet, taken, z, _⟩ :=
      IsaWitness.ModelIface.Arch.S3Interrupt.takePending_cut hUser0 hOff0
        (hsame.1 ▸ entryCfg) (hsame.1 ▸ noNmi) (hsame.1 ▸ noTme) (hsame.1 ▸ ras) htpi
    have low := takeException_vlow_iesb _ record _ _ entry ctx quiet _ _ taken
    have out : InterruptOutcome cls s0 t :=
      ⟨el, rec, _, off, hel, rfl, helT, hrec0, fun hf => by rw [hnoFar] at hf; cases hf⟩
    obtain ⟨_, _, _, saved, _⟩ := hrec0
    have eq := projRegs_of_interrupt hUser0.el0 hUser0.aarch64 out
      (fun i => by rw [low i, z]) (by rw [helT, saved])
    exact .inl ⟨t, fun k => interruptCatch_taken req k htpi, eq.trans (projRegs_congr hsame.1)⟩

end CertiFFI.Card.Execution.Release.Export.ActualEntry
