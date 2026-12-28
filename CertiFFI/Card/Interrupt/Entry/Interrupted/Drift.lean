/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.YBinding
public import CertiFFI.Card.Interrupt.MachineProfile
public import IsaWitness.ModelIface.Step.Export.DebugOffAgree
import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.GprsScope
import IsaWitness.ModelIface.Step.Export.TwoRunMidSubclass

/-!
# What may change between two instructions

An instruction of the Arm model ends in one exact machine state. A real processor does not stand
still there: the timers advance and an interrupt can become pending before the next instruction.
Arm's model does this in a separate step (`__CycleEnd`) that no instruction runs. `Drift` allows
it: every register outside `settings` may change. Memory, the registers a program can see and the
machine settings stay.
-/
open IsaWitness.Release.Export.CycleKeepsUser (agree_emu)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree noAlignCheck_of_agree pstate_EL_of_agree pstate_IL_of_agree pstate_SS_of_agree rLocs rLocs_sub rebuildLocs)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_nRW agree_seeReset agree_tstate census_of_agree kmc_of_agree midLocs nonSecure_of_agree secEnc_of_agree)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers SveV1.stepSupplier
open CertiFFI.Card.Interrupt.Entry
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- The hidden registers the proof of an interrupted run depends on. -/
def settings : List Loc :=
  rebuildLocs ++ templateFields ++ IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs ++
    [.bBitVec_32 ._EDSCR, .bBitVec_32 .EDESR, .bBitVec_64 .PMBLIMITR_EL1, .field .BTypeNext,
      .field .Branchtypetaken]

/-- `t` is `s` after some time without an instruction. -/
def Drift (s t : State) : Prop :=
  ∃ r : Regs, t = { s with regs := r } ∧ userRegs t = userRegs s ∧ Agree settings s.regs r

theorem Drift.refl (s : State) : Drift s s :=
  ⟨s.regs, rfl, rfl, fun x _ =>
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
      (l := x) (r := s.regs) x (List.mem_singleton_self x)⟩

/-- The pending interrupt and the timer are not among the settings. -/
theorem pending_free : ∀ l ∈ settings, ∀ w ∈ [Loc.bOption_InterruptID .__GIC_Pending,
    .field .PhysicalCount, .bBitVec_64 .CNTP_CTL_EL0, .bBitVec_64 .CNTV_CTL_EL0],
    w.overlaps l = false := by decide +kernel

/-- An interrupt can become pending at any point. -/
theorem Drift.pending (s : State) (i : Option InterruptID) :
    Drift s { s with regs := Register.__GIC_Pending.set i s.regs } := by
  refine ⟨_, rfl, rfl, fun l hl => ?_⟩
  have frame : Footprint.Frames [Loc.bOption_InterruptID .__GIC_Pending]
      (Register.__GIC_Pending.set i) := by
    intro r
    have same : r.bank_Option_InterruptID.set .__GIC_Pending
        (r.bank_Option_InterruptID .__GIC_Pending) = r.bank_Option_InterruptID := by
      funext x; cases x <;> rfl
    simp [Footprint.restore, Loc.copy, Register.__GIC_Pending, same]
  exact agree_of_frames frame (fun w hw => pending_free l hl w (by
    rw [List.mem_singleton] at hw; subst hw; exact .head _)) s.regs l (.head _)

variable {r : Launch} {P : VA → Prop} {entry s t : State} {k : LinuxK}

private theorem Drift.agree (h : Drift s t) {ls : List Loc} (sub : ∀ l ∈ ls, l ∈ settings) :
    Agree ls s.regs t.regs := by
  obtain ⟨_, rfl, _, h⟩ := h
  exact fun l hl => h l (sub l hl)

private theorem Drift.rebuild (h : Drift s t) : Agree rebuildLocs s.regs t.regs :=
  h.agree fun l hl => by simp only [settings, List.mem_append]; exact .inl (.inl (.inl hl))

theorem Drift.cfg (h : Drift s t) (v : VA) : cfgAt t v = cfgAt s v := cfgAt_of_agree h.rebuild v

theorem Drift.reset (h : Drift s t) : Drift (resetSeeV42 s) (resetSeeV42 t) := by
  have dis : ∀ l ∈ settings, (Loc.bInt .SEE).overlaps l = false := by decide +kernel
  have user : userRegs (resetSeeV42 t) = userRegs (resetSeeV42 s) := by
    rw [regsOfReset, regsOfReset]
    obtain ⟨_, _, u, _⟩ := h
    exact u
  have a := h.agree (ls := settings) fun _ hl => hl
  have b : Agree settings (resetSeeV42 s).regs (resetSeeV42 t).regs :=
    agree_comp (agree_comp (fun l hl => agree_symm (l := l) (fun x hx => by
      rw [List.mem_singleton] at hx; subst hx; exact agree_seeReset dis s x hl) l (.head _)) a)
      (agree_seeReset dis t)
  obtain ⟨_, rfl, _⟩ := h
  exact ⟨_, rfl, user, b⟩

private theorem Drift.el (h : Drift s t) : t.regs.PSTATE.EL = s.regs.PSTATE.EL :=
  (pstate_EL_of_agree h.rebuild).symm

private theorem Drift.el0 (h : Drift s t) (e : EL0.EL0 s) : EL0.EL0 t := by
  have n := agree_nRW (h.agree (ls := [.pstate .nRW]) (by decide +kernel)) (.head _)
  have i := congrArg Register.SPESampleInFlight.get
    (h.agree (ls := [.bBool .SPESampleInFlight]) (by decide +kernel) _ (.head _))
  have b := agree_b64' (h.agree (ls := [.bBitVec_64 .PMBLIMITR_EL1]) (by decide +kernel))
    .PMBLIMITR_EL1 (.head _)
  have i' : Register.SPESampleInFlight.get s.regs = Register.SPESampleInFlight.get t.regs := by
    simpa [Loc.copy] using! i
  refine ⟨h.el.trans e.1, n.symm.trans e.2.1, i'.symm.trans e.2.2.1, ?_⟩
  unfold EL0.SpeOff EL0.speKey
  exact (congrArg _ b.symm).trans e.2.2.2

private theorem Drift.next (h : Drift s t) :
    Register.BTypeNext.get t.regs = Register.BTypeNext.get s.regs := by
  have b := congrArg Register.BTypeNext.get
    (h.agree (ls := [.field .BTypeNext]) (by decide +kernel) _ (.head _))
  simpa [Loc.copy] using! b.symm

private theorem Drift.taken (h : Drift s t) :
    t.regs.Branchtypetaken = s.regs.Branchtypetaken := by
  have b := congrArg Register.Branchtypetaken.get
    (h.agree (ls := [.field .Branchtypetaken]) (by decide +kernel) _ (.head _))
  simpa [Loc.copy] using! b.symm

private theorem Drift.edscr (h : Drift s t) :
    IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
  have a := h.agree (ls := [.bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0]) (by decide +kernel)
  unfold IsaWitness.Std.Exception.edscrB
  simp only [Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32, Regs.ref_BitVec_64,
    ← agree_b32' a ._EDSCR (by simp), ← agree_b64' a .MDCCSR_EL0 (by simp)]

private theorem Drift.template (h : Drift s t) (old : Template entry s) : Template entry t := by
  have a := h.agree (ls := templateFields) fun l hl => by
    simp only [settings, List.mem_append]; exact .inl (.inl (.inr hl))
  refine ⟨agree_comp (fun l hl => agree_symm (l := l) (fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact a x hl) l (.head _)) old.fields, ?_⟩
  unfold debugPipe
  rw [h.edscr]
  exact old.debug

private theorem Drift.replay (h : Drift s t) (old : ReplayProfile entry s) :
    ReplayProfile entry t := by
  obtain ⟨tpl, guard, upper, host, tbi, next⟩ := old
  refine ⟨h.reset.template tpl, ?_, ?_, ?_, ?_, h.reset.next.trans next⟩
  · intro v b got
    apply guard v b
    have e := h.cfg v
    obtain ⟨_, rfl, _⟩ := h
    unfold UserView.el0FetchGuarded? at got ⊢
    rw [e] at got
    exact got
  · exact fun v c e => upper v c ((h.cfg v).symm.trans e)
  · exact fun v c e => host v c ((h.cfg v).symm.trans e)
  · exact fun v c lo e => tbi v c lo ((h.cfg v).symm.trans e)

private theorem Drift.ready (h : Drift s t) (u : UserReadyCycle s)
    (see : Register.SEE.get t.regs < 0) : UserReadyCycle t := by
  have a := h.rebuild
  have c : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs s.regs t.regs := agree_sub (by decide +kernel) a
  have m : Agree midLocs s.regs t.regs := agree_sub (by decide +kernel) a
  have f := featureAt_of_agree c (by decide)
  have census := census_of_agree c u.census
  have ed := agree_b32' (h.agree (ls := [.bBitVec_32 ._EDSCR]) (by decide +kernel)) ._EDSCR (.head _)
  have off : IsaWitness.Std.Debug.Off t := by
    have d := h.agree (ls := IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs) fun l hl => by
      simp only [settings, List.mem_append]; exact .inl (.inr hl)
    have e := h.edscr
    obtain ⟨_, rfl, _⟩ := h
    exact IsaWitness.ModelIface.Step.DebugOffAgree.debugOff_of_agree u.cfg.debugOff rfl rfl rfl d
      (by rw [e]) (by rw [e]) (by rw [e])
  refine ⟨h.el.trans u.el0, (agree_nRW m (by decide)).symm.trans u.aarch64,
    (f _).symm.trans u.aa64el0, ⟨(f _).symm.trans u.noAArch32Above.1,
      (f _).symm.trans u.noAArch32Above.2.1, (f _).symm.trans u.noAArch32Above.2.2⟩, ?_,
    secEnc_of_agree m u.securityEncoding, census, see, ?_,
    ⟨kmc_of_agree m ed u.cfg.software census.encoding.mairEncodings, off, ?_, ⟨?_, ?_⟩⟩⟩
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
    rw [← agree_b32' (h.agree (ls := [.bBitVec_32 .EDESR]) (by decide +kernel)) .EDESR (.head _)]
    exact u.cfg.cycleReady.edesrZero

private theorem Drift.early (h : Drift s t) (old : EarlyControls s)
    (see : Register.SEE.get t.regs < 0) : EarlyControls t := by
  have a := h.rebuild
  have m : Agree midLocs s.regs t.regs := agree_sub (by decide +kernel) a
  have f := featureAt_of_agree a (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  have hc : Register.HCR_EL2.get s.regs = Register.HCR_EL2.get t.regs :=
    agree_b64' m .HCR_EL2 (by decide)
  have sc : Register.SCR_EL3.get s.regs = Register.SCR_EL3.get t.regs :=
    agree_b64' m .SCR_EL3 (by decide)
  have user := h.ready old.ready see
  refine ⟨user, ?_, (pstate_SS_of_agree a).symm.trans old.noStep,
    (pstate_IL_of_agree a).symm.trans old.legal, ?_,
    syncCfg_of_agree m (by decide) (by decide) (by decide) old.sync,
    nonSecure_of_agree m old.ns, ?_, ?_, (f _).symm.trans old.dit,
    (f _).symm.trans old.ssbs, (f _).symm.trans old.bti,
    fun hg => by rw [← sc]; exact old.gcsEnRes0 ((f _).trans hg)⟩
  · unfold UserView.BttNotReset
    rw [h.taken]
    exact old.noReset
  · obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩, n1, n2, n3⟩ := old.config
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, user.implementationParameters⟩, ?_, ?_, ?_⟩
    all_goals first
      | (rw [← f]; assumption)
      | (unfold noAArch32Above at *; simp only [← f]; assumption)
  · rw [← hc]; exact old.tge
  · rw [← sc]; exact old.irq

private theorem Drift.backing (h : Drift s t) (old : DataMemoryBacked s) (u : UserReadyCycle s)
    (v : UserReadyCycle t) : DataMemoryBacked t := by
  have e := h.cfg
  have le := IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree h.rebuild
    ⟨u.el0, u.aarch64, u.noAArch32Above, u.aa64el0⟩ ⟨v.el0, v.aarch64, v.noAArch32Above, v.aa64el0⟩
    old.littleEndian
  obtain ⟨_, rfl, _⟩ := h
  exact {
    cfg := fun va => by rw [e]; exact old.cfg va
    walkBacked := fun va c hc => old.walkBacked va c ((e va).symm.trans hc)
    pageBacked := fun va c hc => old.pageBacked va c ((e va).symm.trans hc)
    tablesProtected := fun va c hc a hf hw alt halt pa attrs nG gp hok va' c' hc' =>
      old.tablesProtected va c ((e va).symm.trans hc) a hf hw alt halt pa attrs nG gp hok va' c'
        ((e va').symm.trans hc')
    littleEndian := le }

private theorem Drift.memory (h : Drift s t) (old : Mem.Store.MemPremises s)
    (u : UserReadyCycle s) (b : DataMemoryBacked s) : Mem.Store.MemPremises t := by
  have f := featureAt_of_agree h.rebuild
    (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  exact ⟨(f _).symm.trans old.lse2, (f _).symm.trans old.noMTE2,
    noAlignCheck_of_agree h.rebuild u.el0 u.noAArch32Above ⟨0, b.cfg 0⟩ old.noAlignCheck⟩

private theorem Drift.profile (h : Drift s t) (old : MachineProfile entry s) :
    MachineProfile entry t := by
  have see : Register.SEE.get (resetSeeV42 t).regs < 0 := by
    change (Register.SEE.set (-1) t.regs).bank_Int .SEE < 0
    simp [Register.SEE]
  have early := h.reset.early old.early see
  exact ⟨h.replay old.replay, early, h.reset.backing old.backing old.early.ready early.ready,
    h.reset.memory old.memory old.early.ready old.backing⟩

private theorem Drift.access {F : VA → Prop} (h : Drift s t) (a : EntryY.AccessOK F k s) :
    EntryY.AccessOK F k t := by
  have e := h.cfg
  obtain ⟨x, rfl, _⟩ := h
  have rd (v) : el0ReadPA? { s with regs := x } v = el0ReadPA? s v := by
    unfold el0ReadPA?; rw [e]; rfl
  have wr (v) : IsaWitness.Std.Leak.el0WritePA? { s with regs := x } v =
      IsaWitness.Std.Leak.el0WritePA? s v := by
    unfold IsaWitness.Std.Leak.el0WritePA? el0Write?; rw [e]; rfl
  have fe (v) : el0FetchPA? { s with regs := x } v = el0FetchPA? s v := by
    unfold el0FetchPA?; rw [e]; rfl
  have um (v) : userMem { s with regs := x } v = userMem s v := by
    unfold userMem el0ReadByte?; rw [e]; rfl
  have mp (v) : userMap { s with regs := x } v = userMap s v := by
    unfold userMap readTranslation fetchTranslation IsaWitness.Std.UserTranslation.readTranslation
      IsaWitness.Std.UserTranslation.fetchTranslation el0ReadPA?
      el0Write? el0FetchPA?
    simp only [e]; rfl
  have tr (v p) : EntryY.translated { s with regs := x } v p ↔ EntryY.translated s v p := by
    unfold EntryY.translated; rw [rd, wr, fe]
  have lb (v) : EntryY.logicalByte k { s with regs := x } v = EntryY.logicalByte k s v := by
    change (userMem { s with regs := x } v <|> k.stored v) = (userMem s v <|> k.stored v)
    rw [um]
  exact {
    read := fun v p hv got => by rw [rd] at got; rw [um]; exact a.read v p hv got
    fetch := fun v p hv got => a.fetch v p hv ((fe v).symm.trans got)
    write := fun v p hv got => a.write v p hv ((wr v).symm.trans got)
    ram := fun v p hv got => by
      rw [lb, mp]; exact a.ram v p hv ((tr v p).mp got)
    aliases := fun v w p hv got lo other =>
      a.aliases v w p hv ((wr v).symm.trans got) lo ((tr w p).mp other)
    tags := fun v w p q hv al x y => a.tags v w p q hv al ((tr v p).mp x) ((tr w q).mp y)
    tables := fun v p lo got y c hc => a.tables v p lo ((tr v p).mp got) y c ((e y).symm.trans hc) }

/-- Time passing keeps the user registers, every byte of memory and the machine settings. -/
theorem Drift.keeps (h : Drift s t) :
    (entryConfig r P (MachineProfile entry) k s → entryConfig r P (MachineProfile entry) k t) ∧
      Same P k s k t := by
  have el := h.el
  have user : userRegs t = userRegs s := by obtain ⟨_, _, u, _⟩ := h; exact u
  constructor
  · intro c
    unfold entryConfig EntryY.Config at c ⊢
    split at c <;> rename_i level
    · rw [ite_eq_left (el.trans level)]
      exact ⟨⟨h.el0 c.1.1, h.profile c.1.2⟩, h.access c.2⟩
    · rw [ite_eq_right (el ▸ level), user]
      exact c
  · refine ⟨user.symm, fun v _ => ?_⟩
    have e := h.cfg v
    obtain ⟨x, rfl, _⟩ := h
    change (userMem s v <|> k.stored v) = (userMem { s with regs := x } v <|> k.stored v)
    have um : userMem { s with regs := x } v = userMem s v := by
      unfold userMem el0ReadByte?; rw [e]; rfl
    rw [um]

/-- PROPOSED step of the real machine: hardware raises interrupt `i`. Only the pending state changes;
the kernel record, memory and every other register stay. -/
def ArrivalStep (k l : LinuxK) (st : _root_.OSWitness.Machine.RunStep) : Prop :=
  st.env = true ∧ l = k ∧ (∃ i, st.post =
      { st.pre with regs := Register.__GIC_Pending.set (some i) st.pre.regs }) ∧
    ∃ a b c, st.kind = .atomic a b c none ∧ (∀ p, ¬ a p) ∧ (∀ p, ¬ b p) ∧ (∀ p, ¬ c p)

/-- The proposed step meets what the interrupted-run theorem asks of every step that is not an
instruction (`EntryY.Restores`), with no new condition on the user's side. -/
theorem ArrivalStep.restores {l : LinuxK} {st : _root_.OSWitness.Machine.RunStep} (h : ArrivalStep k l st)
    (c : entryConfig r P (MachineProfile entry) k st.pre) :
    Same P k st.pre l st.post ∧ entryConfig r P (MachineProfile entry) l st.post := by
  obtain ⟨_, rfl, ⟨i, eq⟩, _⟩ := h
  have d := Drift.pending st.pre (some i)
  rw [← eq] at d
  exact ⟨(d.keeps (r := r) (entry := entry)).2, (d.keeps (r := r)).1 c⟩

end CertiFFI.Card.Entry.Interrupted
end
