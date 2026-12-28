/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.KeepControls
public import CertiFFI.Card.Interrupt.Early
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.S3RebuildStartDefs
import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.GprsScope
import IsaWitness.ModelIface.Step.Export.TwoRunMidSubclass

open IsaWitness.Release.Export.CycleKeepsUser (agree_emu)
open IsaWitness.Release.Export.S3RebuildCfg (noAlignCheck_of_agree pstate_IL_of_agree pstate_SS_of_agree rLocs rLocs_sub rebuildLocs rebuildLocs_end rebuildLocs_reach)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_nRW agree_seeReset agree_tstate answers_unique census_of_agree kmc_of_agree midLocs nonSecure_of_agree secEnc_of_agree)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Std.SveV1 IsaWitness.Std.Release IsaWitness.Std.Regime
open IsaWitness.Release.Export.FaultProjection
open IsaWitness.Release.Export.TwoRunReachExec
open IsaWitness.Release.Export.TwoRunReplayReady
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export CycleKeepsUser
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- Register-side conditions at the start of the cycle, before polling.
Memory backing and the walk for this PC are separate. -/
structure EarlyControls (s : State) : Prop where
  ready : UserReadyCycle s
  noReset : BttNotReset s.regs
  noStep : s.regs.PSTATE.SS = 0#1
  legal : s.regs.PSTATE.IL = 0#1
  config : CycleInterruptEntryConfig s.regs
  sync : CycleSynchronousEntryConfig s.regs
  ns : NonSecureCycle s.regs
  tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1
  irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1
  dit : featureAt s.regs .FEAT_DIT = true
  ssbs : featureAt s.regs .FEAT_SSBS = true
  bti : featureAt s.regs .FEAT_BTI = true
  /-- `ChipPremises.gcsEnRes0` (D-FIRMWARE-EL3), kept for `OriginControls.gcsEl0Off` (D2758). -/
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1

namespace EarlyControls
variable {s a f t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem ofEntry (chip : ChipPremises s) (os : OsMaintainedPremises s)
    (run : IsaWitness.Release.Export.S3RebuildStart.EntryRun s)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1)
    (irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1)
    (dit : featureAt s.regs .FEAT_DIT = true) (ssbs : featureAt s.regs .FEAT_SSBS = true)
    (bti : featureAt s.regs .FEAT_BTI = true) : EarlyControls s :=
  ⟨⟨run.el0,run.aarch64,chip.aa64el0,chip.noAArch32Above,chip.implementationParameters,
    chip.securityEncoding,chip.census,run.seeClean,run.noTx,
    ⟨os.software,os.debugOff,os.catchQuiet,os.cycleReady⟩⟩,run.hnoReset,os.noStep,
    run.hnoIllegal,chip.intCfg,os.syncCfg,chip.nonSecure,tge,irq,dit,ssbs,bti,chip.gcsEnRes0⟩

theorem interrupt (h : EarlyControls s)
    {v : BitVec 64} (cfg : Translate.cfgAt s v = some c) (host : c.regime = .Regime_EL20) :
    InterruptReady s :=
  ⟨⟨h.ready.el0,h.dit,h.ssbs,h.bti⟩,⟨h.ready.cfg.debugOff,
    ⟨h.ready.el0,h.ready.aarch64,h.ready.noAArch32Above,h.ready.securityEncoding,
      h.ready.aa64el0,h.ready.census.pmuCounters⟩,h.ready.cfg.cycleReady,h.noReset⟩,
    h.config,IsaWitness.ModelIface.Step.Export.GprsScope.el20_of_cfgAt cfg host,h.tge,h.irq⟩

theorem fetch (h : EarlyControls s) (backed : DataMemoryBacked s)
    (got : ifetchAcc s = some acc) (tr : FetchTranslationOutcome s s.regs._PC c acc)
    (clean : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = []) (host : c.regime = .Regime_EL20) : FetchReadyAt s :=
  ⟨c,acc,⟨h.ready,got,tr,clean,h.noStep,h.noReset,h.legal,h.sync,h.ns,backed⟩,host⟩

open S3RebuildCfg

/-- Rebuild debug answers from the reached decoder and carry census from the
cycle start, following CycleKeepsUser.cycleKeeps_gen without a form inventory. -/
private theorem after {sMid u : State} (hU : UserReadyCycle s)
    (hW : ExecW sMid sMid) (hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs s.regs u.regs)
    (hM : Agree midLocs sMid.regs u.regs)
    (hED : u.regs.bank_BitVec_32 ._EDSCR = sMid.regs.bank_BitVec_32 ._EDSCR)
    (htEL : u.regs.PSTATE.EL = 0#2) (hSEE : Register.SEE.get u.regs < 0) :
    UserReadyCycle u := by
  obtain ⟨⟨⟨hOff, hUser, hCyc, -⟩, hNS⟩, hEF, hKMC, -, -, -⟩ := hW
  have eF := featureAt_of_agree hS (by decide)
  have hNSt : NonSecureCycle u.regs := nonSecure_of_agree hM hNS
  have hcensus : CensusReady u.regs := census_of_agree hS hU.census
  have hKMCt : KernelMaintainedCfg u.regs :=
    kmc_of_agree hM hED.symm hKMC hcensus.encoding.mairEncodings
  have hsync : CycleSynchronousEntryConfig u.regs :=
    syncCfg_of_agree hM (by decide) (by decide) (by decide) hEF.1
  have hnRW : u.regs.PSTATE.nRW = 0#1 := by rw [← agree_nRW hM (by decide)]; exact hUser.aarch64
  have hNA : featureAt u.regs .FEAT_AA32EL1 = false ∧ featureAt u.regs .FEAT_AA32EL2 = false ∧
      featureAt u.regs .FEAT_AA32EL3 = false :=
    ⟨(eF _).symm.trans hU.noAArch32Above.1, (eF _).symm.trans hU.noAArch32Above.2.1,
      (eF _).symm.trans hU.noAArch32Above.2.2⟩
  have hUserT : Debug.UserCtx u :=
    ⟨htEL, hnRW, hNA, secEnc_of_agree hM hUser.securityEncoding, (eF _).symm.trans hU.aa64el0,
      hcensus.pmuCounters⟩
  have hOffT : Debug.Off u := by
    obtain ⟨wv, hw, hde, tda, st⟩ := hOff.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers sMid)
    have eB : Exception.edscrB u.regs = Exception.edscrB sMid.regs := by
      unfold Exception.edscrB
      simp only [Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32, Regs.ref_BitVec_64,
        hED, ← agree_b64' hM .MDCCSR_EL0 (by decide)]
    have e0 := answers_unique hOff.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers sMid)
    have eO := agree_b64' hM .OSECCR_EL1 (by decide)
    have hecc := IsaWitness.Std.Debug.edeccr_answers u
    rw [show BitVec.slice (Register.OSECCR_EL1.get u.regs) 0 32 = 0#32 by
      show BitVec.slice (u.regs.bank_BitVec_64 .OSECCR_EL1) 0 32 = 0#32
      rw [← eO]; exact e0.symm] at hecc
    refine ⟨?_, ⟨⟨Exception.edscrB u.regs, IsaWitness.Std.Debug.edscr_answers u, ?_, ?_, ?_⟩,
      hecc, ?_⟩, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUserT hNSt
      hKMCt, ?_, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUserT hNSt
      hKMCt⟩
    · show _get_MDSCR_EL1_Type_SS (u.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1 ∧
        _get_MDSCR_EL1_Type_MDE (u.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
      rw [← agree_b64' hM .MDSCR_EL1 (by decide)]; exact hOff.mdscr
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
    · show _get_EDECR_Type_RCE (u.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_OSUCE (u.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_SS (u.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_PME (u.regs.bank_BitVec_32 .EDECR) = 0#1
      rw [← agree_b32' hM .EDECR (by decide)]; exact hOff.noHalt.edecr
    · show u.regs.bank_Bool .SPESampleInFlight = false
      rw [← agree_bBool' hM .SPESampleInFlight (by decide)]; exact hOff.speIdle
  obtain ⟨⟨-, -, -, -, -, -, -, -, hpar⟩, -, -⟩ := hsync
  refine ⟨htEL, hnRW, (eF _).symm.trans hU.aa64el0, hNA, hpar, hUserT.securityEncoding, hcensus,
    ?_, ?_, ⟨hKMCt, hOffT, ?_, ⟨?_, ?_⟩⟩⟩
  · exact hSEE
  · rcases hU.noTx with h | h
    · exact .inl ((eF _).symm.trans h)
    · exact .inr (by rw [← agree_tstate hS (by decide)]; exact h)
  · show (u.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
    rw [← agree_b64' hS .OSECCR_EL1 (by decide)]; exact hU.cfg.catchQuiet
  · show u.regs.«__emulator_termination_opcode» = none
    rw [← agree_emu hS (by decide)]; exact hU.cfg.cycleReady.emulatorOff
  · show u.regs.bank_BitVec_32 .EDESR = 0#32
    rw [← agree_b32' hM .EDESR (by decide)]; exact hCyc.edesrZero

private theorem frames {z : State} (reach : ReachFrame (resetSeeV42 s) a c)
    (k : Keeps replayWrites a.regs z.regs) (last : EndFrame z t) :
    Agree rebuildLocs (resetSeeV42 s).regs (resetSeeV42 t).regs ∧
    Agree rebuildLocs a.regs (resetSeeV42 t).regs := by
  have first : Agree rebuildLocs (resetSeeV42 s).regs a.regs := reach.agree rebuildLocs_reach
  have dec : ∀ l ∈ rebuildLocs, ∀ w ∈ replayWrites, w.overlaps l = false := by decide +kernel
  have next : Agree rebuildLocs a.regs t.regs := agree_comp
    (b := z.regs) (fun l hl => k l (dec l hl) l (.head _))
      (fun l hl => last l (rebuildLocs_end l hl) l (.head _))
  have fin := agree_comp next (agree_seeReset (by decide +kernel) t)
  exact ⟨agree_comp first fin,fin⟩


private theorem transport (old : EarlyControls s) (user : UserReadyCycle t)
    (ag : Agree rebuildLocs s.regs t.regs) (b : BttNotReset t.regs) :
    EarlyControls t := by
  have ef := featureAt_of_agree ag (rLocs_sub (.field .FeatureImpl) (by simp [rLocs,cfgLocs]))
  have m : Agree midLocs s.regs t.regs := agree_sub (by decide +kernel) ag
  have hc : Register.HCR_EL2.get s.regs = Register.HCR_EL2.get t.regs :=
    agree_b64' m .HCR_EL2 (by decide)
  have sc : Register.SCR_EL3.get s.regs = Register.SCR_EL3.get t.regs :=
    agree_b64' m .SCR_EL3 (by decide)
  refine ⟨user,b,(pstate_SS_of_agree ag).symm.trans old.noStep,
    (pstate_IL_of_agree ag).symm.trans old.legal,?_,
    syncCfg_of_agree m (by decide) (by decide) (by decide) old.sync,
    nonSecure_of_agree m old.ns,?_,?_,(ef _).symm.trans old.dit,
    (ef _).symm.trans old.ssbs,(ef _).symm.trans old.bti,
    fun hg => by rw [← sc]; exact old.gcsEnRes0 ((ef _).trans hg)⟩
  · obtain ⟨⟨l1,l2,l3,l4,l5,l6,l7,l8,l9⟩,n1,n2,n3⟩ := old.config
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,user.implementationParameters⟩,?_,?_,?_⟩
    all_goals first
      | (rw [← ef]; assumption)
      | (unfold noAArch32Above at *; simp only [← ef]; assumption)
  · rw [← hc]; exact old.tge
  · rw [← sc]; exact old.irq

private theorem afterStep {z u : State}
    (old : EarlyControls (resetSeeV42 s)) (reach : ReachFrame (resetSeeV42 s) a c)
    (exec : ExecW a a) (k : Keeps replayWrites a.regs z.regs) (btt : BttNotReset z.regs)
    (event : PMUEvent PMU_EVENT_INST_RETIRED z = .ok () u) (done : userEnd u = .ok () t)
    (last : EndFrame z t) (el : t.regs.PSTATE.EL = 0#2) :
    EarlyControls (resetSeeV42 t) := by
  obtain ⟨ag,mid⟩ := frames reach k last
  have sub : ∀ w ∈ replayWrites, w ∈ integerWrites := by decide +kernel
  have kept : Keeps integerWrites a.regs z.regs :=
    fun l h => k l (fun w hw => h w (sub w hw))
  obtain ⟨ready,_⟩ := ofKeeps (t := z) reach.ready exec.2.1 exec.2.2.2.1 kept btt
  have ed := (IsaWitness.ModelIface.Step.TwoRun.retireFields ready event done).2.2
  have ed' := agree_b32' (k (.bBitVec_32 ._EDSCR) (by decide +kernel)) ._EDSCR (.head _)
  have hED : (resetSeeV42 t).regs.bank_BitVec_32 ._EDSCR = a.regs.bank_BitVec_32 ._EDSCR :=
    Eq.trans ed ed'.symm
  apply transport old (after old.ready exec (agree_sub (by decide +kernel) ag)
    (agree_sub (by decide +kernel) mid) hED el (by
      show (Register.SEE.set (-1) t.regs).bank_Int .SEE < 0
      simp [Register.SEE, Regs.ref_Int_set, RegMap.set])) ag
  have b := last (.field .Branchtypetaken) (by decide +kernel)
  have be : z.regs.Branchtypetaken = t.regs.Branchtypetaken :=
    by simpa [Loc.copy] using congrArg Regs.Branchtypetaken (b _ (.head _))
  change t.regs.Branchtypetaken ≠ _
  rw [← be]
  exact btt

open IsaWitness.Std.Translate

/-- A successful data access is the only alternative. An instruction fetch
from device memory can have both a fault and a success, hence the fetch guard. -/
private theorem okSingle {m : Translate.PhysMem} {v : BitVec 64} {x : Translate.Access} {alt : Alt}
    {p : Nat} {attrs : Attrs} {ng gp : Bool}
    (nf : x.fetch = false) (ha : alt ∈ (translate c m x v).alts)
    (ok : alt.outcome = .ok p attrs ng gp) :
    (translate c m x v).alts = [alt] := by
  suffices ∀ alt ∈ (translate c m x v).alts, alt.outcome = .ok p attrs ng gp →
      (translate c m x v).alts = [alt] from this _ ha ok
  clear ha ok alt
  unfold translate
  split
  · simp
  · simp only [nf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · simp
    · split
      · intro alt ha ok
        simp only [List.mem_flatMap, List.mem_map] at ha
        obtain ⟨_,_,_,_,rfl⟩ := ha
        contradiction
      · split
        · intro alt ha ok
          simp only [List.mem_flatMap, List.mem_map] at ha
          obtain ⟨_,_,_,_,rfl⟩ := ha
          contradiction
        · simp

private theorem oldOk (walk : WalkFrame s t) {x : Translate.Access} {v : BitVec 64}
    (hc : cfgAt s v = some c) (nf : x.fetch = false) {alt : Alt} {p : Nat}
    {attrs : Attrs} {ng gp : Bool}
    (ha : alt ∈ (translate c (memOf t) x v).alts) (ok : alt.outcome = .ok p attrs ng gp) :
    ∃ old ∈ (translate c (memOf s) x v).alts, ∃ n g, old.outcome = .ok p attrs n g := by
  have now : UserTranslation.okAttrs (translate c (memOf t) x v) = some (p,attrs) := by
    unfold UserTranslation.okAttrs
    rw [okSingle nf ha ok]
    obtain ⟨o, u⟩ := alt
    cases ok
    rfl
  have prev := (walk.attrs v c hc x).symm.trans now
  change UserTranslation.okAttrs _ = _ at prev
  unfold UserTranslation.okAttrs at prev
  generalize (translate c (memOf s) x v).alts = l at prev ⊢
  rcases l with _ | ⟨⟨o, u⟩, _ | ⟨b, rest⟩⟩
  · cases prev
  · cases o <;> first | (cases prev; exact ⟨_,.head _,_,_,rfl⟩) | (cases prev; done)
  · cases o <;> cases prev

private theorem memory (h : DataMemoryBacked s) (walk : WalkFrame s t)
    (le : ∀ k : AccessType, runVal (BigEndian k) t = some false) : DataMemoryBacked t := by
  have carryRam : ∀ p, BackedRam s p → BackedRam t p := fun p hp => ⟨walk.present p hp.1,hp.2⟩
  constructor
  · intro v; rw [walk.cfg]; exact h.cfg v
  · intro v c hc x nf d hd i hi
    rw [walk.cfg] at hc
    rw [walk.reads v c hc x] at hd
    exact carryRam _ (h.walkBacked v c hc x nf d hd i hi)
  · intro v c hc x nf alt ha p attrs ng gp ok
    rw [walk.cfg] at hc
    obtain ⟨old,ho,n,g,out⟩ := oldOk walk hc nf ha ok
    obtain ⟨bound,ram⟩ := h.pageBacked v c hc x nf old ho p attrs n g out
    exact ⟨bound,fun i hi => carryRam _ (ram i hi)⟩
  · intro v c hc x nf wr alt ha p attrs ng gp ok y k hk ac d hd
    rw [walk.cfg] at hc hk
    rw [walk.reads y k hk ac] at hd
    obtain ⟨old,ho,n,g,out⟩ := oldOk walk hc nf ha ok
    exact h.tablesProtected v c hc x nf wr old ho p attrs n g out y k hk ac d hd
  · exact le

/-- The next cycle inherits both register readiness and global RAM backing.
The next PC and its fetch translation are supplied at the next row. -/
theorem keeps {d : __InstrEnc × BitVec 32} {w : BitVec 32}
    (old : EarlyControls (resetSeeV42 s)) (hyp : FetchHyp (resetSeeV42 s) c acc)
    (reach : ReachExec (resetSeeV42 s) f a d w) :
    KeepsControls (fun t => EarlyControls (resetSeeV42 t) ∧ DataMemoryBacked (resetSeeV42 t) ∧
      Mem.Store.MemPremises (resetSeeV42 t)) s a := by
  intro z u t k _ btt event done _ last walk el
  have mem : Mem.Store.MemPremises (resetSeeV42 s) := by cases hyp.tr <;> assumption
  have rf := reachFrame hyp reach
  have exec := (sveFetchFrame hyp reach mem).2.2.2.1.1
  have fresh := afterStep old rf exec k btt event done last el
  have ag := (frames rf k last).1
  have ef := featureAt_of_agree ag (rLocs_sub (.field .FeatureImpl) (by simp [rLocs,cfgLocs]))
  have reset : WalkFrame (resetSeeV42 s) (resetSeeV42 t) := by
    have st := walk.trans (WalkFrame.reset t)
    have cfg := (WalkFrame.reset s).cfg
    exact ⟨fun v => (st.cfg v).trans (cfg v).symm,
      fun v c hc => st.reads v c ((cfg v).symm.trans hc),
      fun v c hc => st.attrs v c ((cfg v).symm.trans hc),
      fun v c hc => st.gp v c ((cfg v).symm.trans hc),st.present,
      fun v c hc => st.clean v c ((cfg v).symm.trans hc)⟩
  refine ⟨fresh,memory hyp.hdataBacked reset ?_,(ef _).symm.trans mem.lse2,
    (ef _).symm.trans mem.noMTE2,noAlignCheck_of_agree ag old.ready.el0 old.ready.noAArch32Above
      ⟨_,hyp.hdataBacked.cfg 0⟩ mem.noAlignCheck⟩
  exact IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree ag
    ⟨old.ready.el0,old.ready.aarch64,old.ready.noAArch32Above,old.ready.aa64el0⟩
    ⟨fresh.ready.el0,fresh.ready.aarch64,fresh.ready.noAArch32Above,fresh.ready.aa64el0⟩
    hyp.hdataBacked.littleEndian

end EarlyControls
end CertiFFI.Card.Interrupt
end
