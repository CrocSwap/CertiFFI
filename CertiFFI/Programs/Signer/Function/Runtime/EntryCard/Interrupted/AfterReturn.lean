/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Drift
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResume
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.TwoRunMidSubclass
public import IsaWitness.Release.Export.BtypeNextCycle
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.EdscrRMW
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
public import CertiFFI.Card.Interrupt.KeepControls

/-! What the state after the kernel's return instruction keeps. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.AfterReturn
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Std.SveV1 IsaWitness.Std.Release IsaWitness.Std.Regime
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm agree_of_frames)
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.step_S3MemHelpers SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- The hidden registers that have to be as before. -/
def kept : List Loc := rebuildLocs ++ templateFields

/-- `t` is `s` after the kernel ran and returned. -/
structure Returned (s t : State) : Prop where
  user : OSWitness.Machine.userRegs t = OSWitness.Machine.userRegs s
  mem : t.mem = s.mem
  tags : t.tags = s.tags
  agree : Agree kept s.regs t.regs
  pipe : debugPipe t.regs = debugPipe s.regs
  notReset : BttNotReset t.regs
  next : Register.BTypeNext.get t.regs = 0#2
  spe : EL0.SpeOff t

variable {r : LaunchRecord} {P : VA → Prop} {entry s t : State} {k : LinuxK}

theorem Returned.sub (h : Returned s t) {ls : List Loc} (sub : ∀ l ∈ ls, l ∈ kept) :
    Agree ls s.regs t.regs := fun l hl => h.agree l (sub l hl)
theorem Returned.rebuild (h : Returned s t) : Agree rebuildLocs s.regs t.regs :=
  h.sub fun l hl => by simp only [kept, List.mem_append]; exact .inl hl
theorem Returned.cfg (h : Returned s t) (v : VA) : cfgAt t v = cfgAt s v :=
  cfgAt_of_agree h.rebuild v
theorem Returned.memo (h : Returned s t) : memOf t = memOf s := by unfold memOf; rw [h.mem]

theorem low_pipe (v : BitVec 32) {i : Nat} (hi : i < 25) :
    (_update_EDSCR_Type_PipeAdv v 1#1).getLsbD i = v.getLsbD i := by
  have m : ∀ j : Fin 25, (4261412863#32).getLsbD j = true ∧ (33554432#32).getLsbD j = false := by
    decide
  obtain ⟨a, b⟩ := m ⟨i, hi⟩
  simp only at a b
  simp [_update_EDSCR_Type_PipeAdv, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', a, b]

theorem low_view (r : Regs) {i : Nat} (hi : i < 25) :
    (IsaWitness.Std.Exception.edscrB r).getLsbD i = (Register._EDSCR.get r).getLsbD i := by
  have m : ∀ j : Fin 25, (2684354559#32).getLsbD j = true := by decide
  have a := m ⟨i, hi⟩
  simp only at a
  have b : i < 29 := by omega
  simp [IsaWitness.Std.Exception.edscrB, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    a, b]

theorem Returned.low (h : Returned s t) {i : Nat} (hi : i < 25) :
    (Register._EDSCR.get t.regs).getLsbD i = (Register._EDSCR.get s.regs).getLsbD i := by
  have e := congrArg (fun v : BitVec 32 => v.getLsbD i) h.pipe
  simp only [debugPipe, low_pipe _ hi, low_view _ hi] at e
  exact e

theorem Returned.raw (h : Returned s t) (lo w : Nat) (fit : lo + w ≤ 25) :
    (Register._EDSCR.get t.regs).extractLsb' lo w =
      (Register._EDSCR.get s.regs).extractLsb' lo w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', h.low (show lo + i < 25 by omega)]

theorem Returned.shown (h : Returned s t) (lo w : Nat) (fit : lo + w ≤ 25) :
    (IsaWitness.Std.Exception.edscrB t.regs).extractLsb' lo w =
      (IsaWitness.Std.Exception.edscrB s.regs).extractLsb' lo w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', low_view _ (show lo + i < 25 by omega),
    h.low (show lo + i < 25 by omega)]

theorem Returned.view (h : Returned s t) :
    _get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB t.regs) =
        _get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_TDA (IsaWitness.Std.Exception.edscrB t.regs) =
        _get_EDSCR_Type_TDA (IsaWitness.Std.Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_STATUS (IsaWitness.Std.Exception.edscrB t.regs) =
        _get_EDSCR_Type_STATUS (IsaWitness.Std.Exception.edscrB s.regs) :=
  ⟨h.shown 14 1 (by decide), h.shown 21 1 (by decide), h.shown 0 6 (by decide)⟩

theorem Returned.el (h : Returned s t) : t.regs.PSTATE.EL = s.regs.PSTATE.EL :=
  (pstate_EL_of_agree h.rebuild).symm

theorem Returned.el0 (h : Returned s t) (e : EL0.EL0 s) : EL0.EL0 t := by
  have n := agree_nRW (h.sub (ls := [.pstate .nRW]) (by decide +kernel)) (.head _)
  have i := congrArg Register.SPESampleInFlight.get
    (h.sub (ls := [.bBool .SPESampleInFlight]) (by decide +kernel) _ (.head _))
  have i' : Register.SPESampleInFlight.get s.regs = Register.SPESampleInFlight.get t.regs := by
    simpa [Loc.copy] using! i
  exact ⟨h.el.trans e.1, n.symm.trans e.2.1, i'.symm.trans e.2.2.1, h.spe⟩

theorem Returned.template (h : Returned s t) (old : Template entry s) : Template entry t := by
  have a := h.sub (ls := templateFields) fun l hl => by
    simp only [kept, List.mem_append]; exact .inr hl
  refine ⟨agree_comp (fun l hl => agree_symm (l := l) (fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact a x hl) l (.head _)) old.fields, ?_⟩
  exact h.pipe.trans old.debug

theorem Returned.reset (h : Returned s t) : Returned (resetSeeV42 s) (resetSeeV42 t) := by
  have dis : ∀ l ∈ kept, (Loc.bInt .SEE).overlaps l = false := by decide +kernel
  refine ⟨?_, h.mem, h.tags, ?_, h.pipe, h.notReset, h.next, h.spe⟩
  · rw [regsOfReset, regsOfReset]; exact h.user
  · exact agree_comp (agree_comp (fun l hl => agree_symm (l := l) (fun x hx => by
      rw [List.mem_singleton] at hx; subst hx; exact agree_seeReset dis s x hl) l (.head _)) h.agree)
      (agree_seeReset dis t)

theorem Returned.guarded (h : Returned s t) (v : VA) :
    UserView.el0FetchGuarded? t v = UserView.el0FetchGuarded? s v := by
  unfold UserView.el0FetchGuarded?
  rw [h.cfg v, h.memo]

theorem Returned.replay (h : Returned s t) (old : ReplayProfile entry s) :
    ReplayProfile entry t := by
  obtain ⟨tpl, guard, upper, host, tbi, _⟩ := old
  refine ⟨h.reset.template tpl, fun v b got => guard v b ((h.guarded v).symm.trans got),
    fun v c e => upper v c ((h.cfg v).symm.trans e), fun v c e => host v c ((h.cfg v).symm.trans e),
    fun v c lo e => tbi v c lo ((h.cfg v).symm.trans e), h.next⟩

theorem Returned.atom (h : Returned s t) (k : Bank_BitVec_32) (e : k = ._EDSCR) (lo w : Nat)
    (v : BitVec w) (fit : lo + w ≤ 25) :
    (Atom.sys32 k lo w v).holds t.regs = (Atom.sys32 k lo w v).holds s.regs := by
  subst e
  have x := h.raw lo w fit
  change (t.regs.bank_BitVec_32 ._EDSCR).extractLsb' lo w =
    (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' lo w at x
  simp only [Atom.holds, x]

theorem Returned.kmc (h : Returned s t) (old : KernelMaintainedCfg s.regs)
    (mair : MairEncodingsWellFormed t.regs) : KernelMaintainedCfg t.regs := by
  have m : Agree midLocs s.regs t.regs := agree_sub (by decide +kernel) h.rebuild
  obtain ⟨atoms, ed, -, e0⟩ := old
  refine ⟨?_, ?_, mair, ?_⟩
  · intro a ha
    have was := atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first
      | exact (Atom.holds_of_agree m _ rfl (by decide)).symm.trans was
      | exact (h.atom _ rfl _ _ _ (by decide)).trans was
  · rcases ed with ed | ed
    · exact .inl ((h.atom _ rfl _ _ _ (by decide)).trans ed)
    · exact .inr ((h.atom _ rfl _ _ _ (by decide)).trans ed)
  · have e1 := agree_b64' m .SCR_EL3 (by decide)
    have e2 := agree_b64' m .HCR_EL2 (by decide)
    have e3 := agree_b64' m .TCR_EL1 (by decide)
    have e4 := agree_b64' m .TCR_EL2 (by decide)
    have e5 := agree_b32' m .SCR (by decide)
    have e6 := agree_features' m (by decide)
    unfold EL0E0pd1 at e0 ⊢
    rwa [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]

theorem Returned.ready (h : Returned s t) (u : UserReadyCycle s) (ns : NonSecureCycle s.regs)
    (see : Register.SEE.get t.regs < 0) : UserReadyCycle t := by
  have a := h.rebuild
  have c : Agree cfgLocs s.regs t.regs := agree_sub (by decide +kernel) a
  have m : Agree midLocs s.regs t.regs := agree_sub (by decide +kernel) a
  have f := featureAt_of_agree c (by decide)
  have census := census_of_agree c u.census
  have kmc := h.kmc u.cfg.software census.encoding.mairEncodings
  have nst := nonSecure_of_agree m ns
  have na : featureAt t.regs .FEAT_AA32EL1 = false ∧ featureAt t.regs .FEAT_AA32EL2 = false ∧
      featureAt t.regs .FEAT_AA32EL3 = false := ⟨(f _).symm.trans u.noAArch32Above.1,
    (f _).symm.trans u.noAArch32Above.2.1, (f _).symm.trans u.noAArch32Above.2.2⟩
  have user : IsaWitness.Std.Debug.UserCtx t := ⟨h.el.trans u.el0,
    (agree_nRW m (by decide)).symm.trans u.aarch64, na, secEnc_of_agree m u.securityEncoding,
    (f _).symm.trans u.aa64el0, census.pmuCounters⟩
  have off : IsaWitness.Std.Debug.Off t := by
    have old := u.cfg.debugOff
    obtain ⟨wv, hw, hde, tda, st⟩ := old.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers s)
    subst ew
    have e0 := answers_unique old.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers s)
    have eO := agree_b64' m .OSECCR_EL1 (by decide)
    have hecc := IsaWitness.Std.Debug.edeccr_answers t
    rw [show BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32 = 0#32 by
      show BitVec.slice (t.regs.bank_BitVec_64 .OSECCR_EL1) 0 32 = 0#32
      rw [← eO]; exact e0.symm] at hecc
    refine ⟨?_, ⟨⟨_, IsaWitness.Std.Debug.edscr_answers t, h.view.1.trans hde,
      h.view.2.1.trans tda, by rw [h.view.2.2]; exact st⟩, hecc, ?_⟩,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user nst kmc, ?_,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user nst kmc⟩
    · show _get_MDSCR_EL1_Type_SS (t.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1 ∧
        _get_MDSCR_EL1_Type_MDE (t.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
      rw [← agree_b64' m .MDSCR_EL1 (by decide)]; exact old.mdscr
    · show _get_EDECR_Type_RCE (t.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_OSUCE (t.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_SS (t.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_PME (t.regs.bank_BitVec_32 .EDECR) = 0#1
      rw [← agree_b32' m .EDECR (by decide)]; exact old.noHalt.edecr
    · show t.regs.bank_Bool .SPESampleInFlight = false
      rw [← agree_bBool' m .SPESampleInFlight (by decide)]; exact old.speIdle
  refine ⟨h.el.trans u.el0, (agree_nRW m (by decide)).symm.trans u.aarch64, (f _).symm.trans u.aa64el0, na, ?_,
    secEnc_of_agree m u.securityEncoding, census, see, ?_, ⟨kmc, off, ?_, ⟨?_, ?_⟩⟩⟩
  · have p := u.implementationParameters
    unfold ImplementationParametersWellFormed maximumNonStreamingVectorLength at p ⊢
    simpa only [Register.«__max_implemented_sveveclen», Register.«__max_implemented_smeveclen»,
      Regs.ref_Int, ← agree_bInt' m .«__max_implemented_sveveclen» (by decide),
      ← agree_bInt' m .«__max_implemented_smeveclen» (by decide), ← f] using p
  · rcases u.noTx with x | x
    · exact .inl ((f _).symm.trans x)
    · exact .inr (by rw [← agree_tstate c (by decide)]; exact x)
  · change (t.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
    rw [← agree_b64' c .OSECCR_EL1 (by decide)]
    exact u.cfg.catchQuiet
  · change t.regs.«__emulator_termination_opcode» = none
    rw [← agree_emu c (by decide)]
    exact u.cfg.cycleReady.emulatorOff
  · change t.regs.bank_BitVec_32 .EDESR = 0#32
    rw [← agree_b32' m .EDESR (by decide)]
    exact u.cfg.cycleReady.edesrZero

theorem Returned.early (h : Returned s t) (old : EarlyControls s)
    (see : Register.SEE.get t.regs < 0) : EarlyControls t := by
  have a := h.rebuild
  have m : Agree midLocs s.regs t.regs := agree_sub (by decide +kernel) a
  have f := featureAt_of_agree a (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  have hc : Register.HCR_EL2.get s.regs = Register.HCR_EL2.get t.regs :=
    agree_b64' m .HCR_EL2 (by decide)
  have sc : Register.SCR_EL3.get s.regs = Register.SCR_EL3.get t.regs :=
    agree_b64' m .SCR_EL3 (by decide)
  have user := h.ready old.ready old.ns see
  refine ⟨user, ?_, (pstate_SS_of_agree a).symm.trans old.noStep,
    (pstate_IL_of_agree a).symm.trans old.legal, ?_,
    syncCfg_of_agree m (by decide) (by decide) (by decide) old.sync,
    nonSecure_of_agree m old.ns, ?_, ?_, (f _).symm.trans old.dit,
    (f _).symm.trans old.ssbs, (f _).symm.trans old.bti,
    fun hg => by rw [← sc]; exact old.gcsEnRes0 ((f _).trans hg)⟩
  · unfold UserView.BttNotReset
    exact h.notReset
  · obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩, n1, n2, n3⟩ := old.config
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, user.implementationParameters⟩, ?_, ?_, ?_⟩
    all_goals first
      | (rw [← f]; assumption)
      | (unfold noAArch32Above at *; simp only [← f]; assumption)
  · rw [← hc]; exact old.tge
  · rw [← sc]; exact old.irq

theorem Returned.backed (h : Returned s t) (old : DataMemoryBacked s) (u : UserReadyCycle s)
    (v : UserReadyCycle t) : DataMemoryBacked t := by
  have e := h.cfg
  have le := S3RebuildMem.littleEndian_of_agree h.rebuild
    ⟨u.el0, u.aarch64, u.noAArch32Above, u.aa64el0⟩ ⟨v.el0, v.aarch64, v.noAArch32Above, v.aa64el0⟩
    old.littleEndian
  have ti : TakenInv s t := by
    refine ⟨h.tags, fun q hq => (hq (congrArg (fun m => m.get? q) h.mem)).elim, ?_, ?_⟩
    · intro _ _ _ _ _ _
      exact ⟨fun _ _ _ => by rw [h.memo], fun x => h.memo ▸ x, fun _ => by rw [h.memo],
        .inr (by rw [h.memo])⟩
    · intro p hp; rw [h.mem]; exact hp
  exact S3RebuildMem.dataBacked_of_taken old e ti le

theorem Returned.memory (h : Returned s t) (old : Mem.Store.MemPremises s)
    (u : UserReadyCycle s) (b : DataMemoryBacked s) : Mem.Store.MemPremises t := by
  have f := featureAt_of_agree h.rebuild
    (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  exact ⟨(f _).symm.trans old.lse2, (f _).symm.trans old.noMTE2,
    noAlignCheck_of_agree h.rebuild u.el0 u.noAArch32Above ⟨0, b.cfg 0⟩ old.noAlignCheck⟩

theorem Returned.profile (h : Returned s t) (old : MachineProfile entry s) :
    MachineProfile entry t := by
  have see : Register.SEE.get (resetSeeV42 t).regs < 0 := by
    change (Register.SEE.set (-1) t.regs).bank_Int .SEE < 0
    simp [Register.SEE]
  have early := h.reset.early old.early see
  exact ⟨h.replay old.replay, early, h.reset.backed old.backing old.early.ready early.ready,
    h.reset.memory old.memory old.early.ready old.backing⟩

theorem Returned.access {F : VA → Prop} (h : Returned s t) (a : EntryY.AccessOK F k s) :
    EntryY.AccessOK F k t := by
  have e := h.cfg
  have mo := h.memo
  have mm := h.mem
  have rd (v) : el0ReadPA? t v = el0ReadPA? s v := by unfold el0ReadPA?; rw [e, mo]
  have wr (v) : IsaWitness.Std.Leak.el0WritePA? t v = IsaWitness.Std.Leak.el0WritePA? s v := by
    unfold IsaWitness.Std.Leak.el0WritePA? el0Write?; rw [e, mo]
  have fe (v) : el0FetchPA? t v = el0FetchPA? s v := by unfold el0FetchPA?; rw [e, mo]
  have um (v) : userMem t v = userMem s v := by
    unfold userMem el0ReadByte?; rw [e, mo, mm]
  have mp (v) : userMap t v = userMap s v := by
    unfold userMap readTranslation fetchTranslation IsaWitness.Std.UserTranslation.readTranslation
      IsaWitness.Std.UserTranslation.fetchTranslation el0ReadPA? el0Write? el0FetchPA?
    simp only [e, mo]
  have tr (v p) : EntryY.translated t v p ↔ EntryY.translated s v p := by
    unfold EntryY.translated; rw [rd, wr, fe]
  have lb (v) : EntryY.logicalByte k t v = EntryY.logicalByte k s v := by
    change (userMem t v <|> k.stored v) = (userMem s v <|> k.stored v)
    rw [um]
  exact {
    read := fun v p hv got => by rw [rd] at got; rw [um, mm]; exact a.read v p hv got
    fetch := fun v p hv got => a.fetch v p hv ((fe v).symm.trans got)
    write := fun v p hv got => a.write v p hv ((wr v).symm.trans got)
    ram := fun v p hv got => by
      rw [lb, mp, mm]
      obtain ⟨b, x⟩ := a.ram v p hv ((tr v p).mp got)
      exact ⟨⟨by rw [mm]; exact b.1, b.2⟩, x⟩
    aliases := fun v w p hv got lo other =>
      a.aliases v w p hv ((wr v).symm.trans got) lo ((tr w p).mp other)
    tags := fun v w p q hv al x y => a.tags v w p q hv al ((tr v p).mp x) ((tr w q).mp y)
    tables := fun v p lo got y c hc => by
      rw [mo]; exact a.tables v p lo ((tr v p).mp got) y c ((e y).symm.trans hc) }

theorem Returned.side (h : Returned s t) : userSide t = userSide s :=
  CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer.same_view h.cfg h.mem h.user

theorem Returned.config (h : Returned s t) (el : s.regs.PSTATE.EL = 0#2)
    (c : entryConfig r P (MachineProfile entry) k s) :
    entryConfig r P (MachineProfile entry) k t := by
  unfold entryConfig EntryY.Config at c ⊢
  rw [ite_eq_left el] at c
  rw [ite_eq_left (h.el.trans el)]
  exact ⟨⟨h.el0 c.1.1, h.profile c.1.2⟩, h.access c.2⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.AfterReturn
