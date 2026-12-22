/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.EventsPrefix
public import CertiFFI.Card.Execution.Release.Export.RetryOutcome
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import CertiFFI.Card.Execution.Proof.ProjOfExec
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection

/-! Successful instruction fetch, using the translation and payload events at the S4 cut. -/

open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Execution.Release.Export.Retry
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2 IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.ModelIface.Step.Leak.L3A
set_option autoImplicit false
set_option linter.unusedSectionVars false
public section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hFW : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

private theorem cycleExecReady_of_s3Hyp {canon inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon inv s c acc) : CycleExecReady s :=
  ⟨⟨H.ready.cfg.debugOff,
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
     H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
    H.ready.cfg.cycleReady, H.hnoReset⟩,
   H.nonSecure⟩

private theorem s1Enabled_ifetch_eq_gpr {r : Regime} (hv1 : Translate.isV1Regime r = true)
    (u : State) :
    Translate.runVal (AArch64_S1Enabled r .AccessType_IFETCH) u =
      Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) u := by
  cases r <;> simp only [Translate.isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rfl

variable [hA : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

theorem instructionFetch_noDataV3 {canon inv : InventoryWitnesses} {s s4 sF : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (H : S3HypFullG canon inv s c acc) (hRF : ReachFetch s s4 drawn)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF) :
    EventsPrefix s4 sF ∧ NoSveData s4 sF ∧
      Leak.dataVATraceV3 (Leak.eventDelta s4 sF) = [] ∧ StepReady sF := by
  have hSA := hA.singleAlt
  obtain ⟨hC4, hU4, hmem4, htags4, hregs4, hCfg4, hFW4⟩ := s4_chain_v2 hCL H hRF
  have hPC4 : s4.regs._PC = s.regs._PC := by rw [hregs4]; rfl
  have hIL4 : s4.regs.PSTATE.IL = 0#1 := by rw [hregs4]; exact H.hnoIllegal
  have hSync4 : CycleSynchronousEntryConfig s4.regs := by rw [hregs4]; exact H.syncCfg
  obtain ⟨acc4, hacc4, hty4, hel4, hss4, haccEq4, htx4, hnf4, hff4, hls4, hta4, ha324⟩ :=
    hEC.ifetchAcc_scoped_step hC4
  have hIn0 : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have hAccOrig : Translate.accessOf acc true = fetchAccess := by
    have := hIn0.kind
    -- `H.hacc : ifetchAcc s = some acc` implies `acc.acctype = .AccessType_IFETCH`,
    -- and `accessOf acc true` depends only on `acctype` and `aligned`
    have haccS := hEC.ifetchAcc_scoped_step (cycleExecReady_of_s3Hyp H)
    obtain ⟨a', ha', -, -, -, hfa', -⟩ := haccS
    rw [H.hacc] at ha'
    have := Option.some.inj ha'
    subst this
    exact hfa'
  have hAccEq : Translate.accessOf acc4 true = Translate.accessOf acc true :=
    haccEq4.trans hAccOrig.symm
  have hIn4 : Translate.InScope s4 s4.regs._PC acc4 c := by
    have hc4 : Translate.cfgAt s4 s4.regs._PC = some c := by
      rw [hCfg4, hPC4]; exact hIn0.cfg
    obtain ⟨_, hFacts4⟩ := hTF.cfgAt_facts hc4
    have hSec0 : IsaWitness.Std.Mem.security0 s4.regs = .SS_NonSecure := by
      unfold IsaWitness.Std.Mem.security0
      simp only [hC4.2.1, hC4.2.2.1, hC4.2.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rfl
    have hCurSS : Translate.runVal (CurrentSecurityState ()) s4 = some acc4.ss := by
      rw [hss4]; exact currentSecurity s4 hC4 hSec0
    have hS1 : Translate.runVal (AArch64_S1Enabled c.regime acc4.acctype) s4 = some true := by
      rw [hty4, s1Enabled_ifetch_eq_gpr hFacts4.v1 s4]; exact hFacts4.s1
    exact {
      cfg := hc4, el0 := hel4, nonsecure := hss4, kind := .inr (.inl hty4)
      plain := ⟨htx4, hnf4, hff4, hls4, hta4, ha324⟩
      s1on := hS1, execEL0 := hC4.1.user.el0, aarch64 := hC4.1.user.aarch64
      aa64el0 := hC4.1.user.aa64el0, noA32 := hC4.1.user.noAArch32Above
      curSS := hCurSS, noSPE := hC4.1.off.speIdle
      debugQuiet := hMH.el0_scope_debug hC4.1.user hC4.1.off hC4.2.1 hSec0
      descMem := by
        have hmemOf : Translate.memOf s4 = Translate.memOf s := by
          unfold Translate.memOf; rw [hmem4]
        intro a ha i hi
        rw [hmemOf, hAccEq, hPC4] at ha
        simpa only [hmem4] using hIn0.descMem a ha i hi
    }
  have hM4 : Mem.Store.MemPremises s4 := by
    have hM0 := H.memCfg
    have hEL0 : s.regs.PSTATE.EL = 0#2 := H.ready.el0
    have hEL4 : s4.regs.PSTATE.EL = 0#2 := hC4.1.user.el0
    have hc0 : Translate.cfgAt s s.regs._PC = some c := hIn0.cfg
    have hc4 : Translate.cfgAt s4 s.regs._PC = some c := (hCfg4 _).trans hc0
    obtain ⟨_, hF0⟩ := hTF.cfgAt_facts hc0
    obtain ⟨_, hF4⟩ := hTF.cfgAt_facts hc4
    have hAlEq : Translate.runVal (AlignmentEnforced ()) s4 =
        Translate.runVal (AlignmentEnforced ()) s := by
      rw [hMH.alignmentEnforced_of_regime hEL4 hC4.1.user.noAArch32Above hF4.v1 hF4.regime,
          hMH.alignmentEnforced_of_regime hEL0 H.ready.noAArch32Above hF0.v1 hF0.regime]
      rw [hregs4]; rfl
    exact {
      lse2 := by rw [hregs4]; exact hM0.lse2
      noMTE2 := by rw [hregs4]; exact hM0.noMTE2
      noAlignCheck := hAlEq.trans hM0.noAlignCheck }
  have hmemOf : Translate.memOf s4 = Translate.memOf s := by unfold Translate.memOf; rw [hmem4]
  have htr4 : FetchTranslationOutcome s4 s4.regs._PC c acc4 := by
    cases H.tr with
    | mapped _ _ allOk =>
      exact .mapped hIn4 hM4 (by
        rw [hmemOf, hAccEq, hPC4, hmem4]; exact allOk)
    | fault k lvl _ _ allFault =>
      exact .fault k lvl hIn4 hM4 (by
        rw [hmemOf, hAccEq, hPC4]; exact allFault)
  have hRes4 : (Translate.translate c (Translate.memOf s4) (Translate.accessOf acc4 true)
      s4.regs._PC).residuals = [] := by
    rw [hmemOf, hAccEq, hPC4]; exact H.noResidual
  obtain ⟨hOut, _⟩ := hS4 s4 c acc4 hU4 hSync4 hacc4 htr4 hIL4 hRes4
  cases hOut with
  | exc cls t hrun _ _ =>
    rw [hPC4] at hrun; rw [hF] at hrun; cases hrun
  | ok w' t hrun haligned halt htags _ =>
    have hrun' : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .ok (.__A64, w') t := by rw [← hPC4]; exact hrun
    have hEq := EStateM.Result.ok.inj (hrun'.symm.trans hF)
    have hw' : w' = w := (Prod.mk.inj hEq.1).2
    have ht' : t = sF := hEq.2
    subst w' t
    have hal4 : s4.regs._PC.toNat % 4 = 0 := by
      have h0 : s4.regs._PC.toNat % 4 = (s4.regs._PC.extractLsb' 0 2).toNat := by
        simp [BitVec.extractLsb']
      rw [h0, haligned]; rfl
    have scope4 : FetchScope s4 :=
      ⟨⟨hC4.1.user.el0, hC4.1.user.aarch64, hIL4, hal4, by rw [hregs4]; exact H.noStep⟩,
       hC4.1.off.mdscr.1, ⟨acc4, c, hacc4, hIn4⟩⟩
    obtain ⟨alt, haltMem, pa, a, nG, gp, haltOk, hmemF, hwEq, _⟩ := halt
    have hMapped : ∀ alt ∈ (Translate.translate c (Translate.memOf s)
        (Translate.accessOf acc true) s.regs._PC).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
          (∀ i < 4, ((Translate.applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) := by
      cases H.tr with
      | mapped _ _ allOk => exact allOk
      | fault k lvl _ _ allFault =>
        rw [hmemOf, hAccEq, hPC4] at haltMem
        have := allFault alt haltMem
        rw [haltOk] at this; cases this
    have haltMemS : alt ∈ (Translate.translate c (Translate.memOf s)
        (Translate.accessOf acc true) s.regs._PC).alts := by
      rw [hmemOf, hAccEq, hPC4] at haltMem; exact haltMem
    obtain ⟨pa', a', g', p', hok', hmmio', _, hbacked'⟩ := hMapped alt haltMemS
    rw [haltOk] at hok'
    have hpaEq : pa' = pa := by cases hok'; rfl
    subst pa'
    have hokRes : Translate.okResult (Translate.translate c (Translate.memOf s4) fetchAccess
        s4.regs._PC) = some (pa, alt.update) := by
      have hlen := hSA c (Translate.memOf s4) fetchAccess s4.regs._PC (by
        rw [← haccEq4]; exact hRes4)
      have hmem' : alt ∈ (Translate.translate c (Translate.memOf s4) fetchAccess
          s4.regs._PC).alts := by rw [← haccEq4]; exact haltMem
      cases hx : (Translate.translate c (Translate.memOf s4) fetchAccess s4.regs._PC).alts with
      | nil => rw [hx] at hlen; cases hlen
      | cons x l =>
        cases l with
        | nil =>
          rw [hx] at hmem'
          have hax : alt = x := List.mem_singleton.mp hmem'
          subst hax
          unfold Translate.okResult; rw [hx]
          rcases alt with ⟨o, u⟩; simp only at haltOk; subst haltOk; rfl
        | cons y l => rw [hx] at hlen; simp at hlen
    have view := hA.fetchWord_readWordLE s4 _ c pa alt.update hIn4.cfg hal4 hokRes
      hmmio' (by rw [hmem4]; exact hbacked')
    rw [← hwEq] at view
    have host4 : Translate.runVal (TranslationRegime EL0) s4 = some .Regime_EL20 := by
      obtain ⟨_, f0⟩ := hTF.cfgAt_facts hIn0.cfg
      obtain ⟨_, f4⟩ := hTF.cfgAt_facts hIn4.cfg
      rw [f4.regime]; rw [f0.regime] at host; exact host
    obtain ⟨δ, app, nil⟩ := fetch_mapped_noData s4 scope4 c hIn4.cfg (by
      rw [← haccEq4, hmemOf, hAccEq, hPC4]
      intro a ha
      obtain ⟨p, attrs, ng, gp, ok, ram, _⟩ := hMapped a ha
      exact ⟨p, attrs, ng, gp, ok, by simpa using ram 0 (by decide)⟩)
      w view host4 hC4.1.off.mdscr.2 (hde_of_off hC4.1.off)
    rw [hrun] at app
    change sF.events.toList = s4.events.toList ++ δ at app
    have ht : Leak.dataVATraceV3 (Leak.eventDelta s4 sF) = [] := by
      rw [Leak.eventDelta_of_append app]; exact nil
    exact ⟨⟨δ, app⟩, noSveOfEmpty ht, ht,
      (hEC.fetch_mapped_regs_step hC4 scope4 view hrun).2.1⟩

end
end CertiFFI.Card.Execution.Release.Export.Retry
