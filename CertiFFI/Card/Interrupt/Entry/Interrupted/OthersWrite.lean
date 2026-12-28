/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
public import CertiFFI.Card.Interrupt.WalkFrame
public import CertiFFI.Card.Interrupt.OriginStart
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.TablesPres
public import CertiFFI.Card.Interrupt.Entry.Shared
public import IsaWitness.ModelIface.Step.Export.DebugOffRegs

/-! The step `Others` is not empty. In every state that meets the conditions, any byte that the program
can write outside the declared memory may get any value. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.UserView
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- `s` after somebody has written `b` to the byte at the physical address `p`. -/
def written (s : State) (p : Nat) (b : BitVec 8) : State := { s with mem := s.mem.insert p b }

variable {r : Launch} {P F : VA → Prop} {entry s : State} {k : LinuxK} {p : Nat} {b : BitVec 8}

/-- No walk reads the byte at `p`. -/
def NoTable (s : State) (p : Nat) : Prop :=
  ∀ y c, cfgAt s y = some c → ∀ a : IsaWitness.Std.Translate.Access,
    ∀ d ∈ (translate c (memOf s) a y).reads, ∀ i < 8, p ≠ d + i

theorem written_cfg (v : VA) : cfgAt (written s p b) v = cfgAt s v :=
  IsaWitness.Release.TwoRun.cfgAt_with_mem s _ v

theorem written_get {q : Nat} (ne : p ≠ q) : (written s p b).mem.get? q = s.mem.get? q := by
  simp [written, Std.ExtHashMap.getElem?_insert, ne]

theorem written_walk (free : NoTable s p) {v : VA} {c : Cfg} (h : cfgAt s v = some c)
    (a : IsaWitness.Std.Translate.Access) :
    translate c (memOf (written s p b)) a v = translate c (memOf s) a v := by
  apply IsaWitness.Std.Translate.readSetLocal (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch)
  intro d hd i hi
  have g := written_get (s := s) (b := b) (free v c h a d hd i hi)
  unfold memOf
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, g]

theorem written_present {q : Nat} (h : (s.mem.get? q).isSome) : ((written s p b).mem.get? q).isSome := by
  by_cases e : p = q
  · subst e; simp [written]
  · rw [written_get e]; exact h

theorem written_frame (free : NoTable s p) : WalkFrame s (written s p b) :=
  ⟨written_cfg, fun _ _ h a => by rw [written_walk free h], fun _ _ h a => by rw [written_walk free h],
    fun _ _ h a => by rw [written_walk free h], fun _ h => written_present h,
    fun _ _ h a e => by rw [written_walk free h]; exact e⟩

theorem written_early (h : EarlyControls s) : EarlyControls (written s p b) := by
  obtain ⟨⟨el, a64, a64el0, no32, impl, sec, census, see, tx, ⟨soft, off, quiet, cyc⟩⟩, noReset, noStep, legal, config, sync, ns, tge, irq,
    dit, ssbs, bti, gcs⟩ := h
  exact ⟨⟨el, a64, a64el0, no32, impl, sec, census, see, tx,
    ⟨soft, IsaWitness.ModelIface.Step.DebugOffRegs.debugOff_of_regs (s := s) rfl off, quiet, cyc⟩⟩, noReset, noStep, legal, config, sync, ns, tge, irq,
    dit, ssbs, bti, gcs⟩

theorem written_backed (free : NoTable s p) (old : DataMemoryBacked s) (u : UserReadyCycle s) :
    DataMemoryBacked (written s p b) := by
  have ram : ∀ q, BackedRam s q → BackedRam (written s p b) q := fun q h => ⟨written_present h.1, h.2⟩
  refine ⟨fun va => by rw [written_cfg]; exact old.cfg va, ?_, ?_, ?_, ?_⟩
  · intro va c hc a hf d hd i hi
    have hc := (written_cfg (p := p) (b := b) va).symm.trans hc
    rw [written_walk free hc] at hd
    exact ram _ (old.walkBacked va c hc a hf d hd i hi)
  · intro va c hc a hf alt ha pa attrs nG gp ok
    have hc := (written_cfg (p := p) (b := b) va).symm.trans hc
    rw [written_walk free hc] at ha
    obtain ⟨x, y⟩ := old.pageBacked va c hc a hf alt ha pa attrs nG gp ok
    exact ⟨x, fun i hi => ram _ (y i hi)⟩
  · intro va c hc a hf hw alt ha pa attrs nG gp ok va' c' hc' a' d hd
    have hc := (written_cfg (p := p) (b := b) va).symm.trans hc
    have hc' := (written_cfg (p := p) (b := b) va').symm.trans hc'
    rw [written_walk free hc] at ha
    rw [written_walk free hc'] at hd
    exact old.tablesProtected va c hc a hf hw alt ha pa attrs nG gp ok va' c' hc' a' d hd
  · exact IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree (a := s) (b := written s p b)
      (fun l _ => IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
        (l := l) (r := s.regs) l (List.mem_singleton_self l))
      ⟨u.el0, u.aarch64, u.noAArch32Above, u.aa64el0⟩ ⟨u.el0, u.aarch64, u.noAArch32Above, u.aa64el0⟩
      old.littleEndian

theorem written_profile (free : NoTable s p) (old : MachineProfile entry s) :
    MachineProfile entry (written s p b) := by
  have f := WalkFrame.reset s
  have free' : NoTable (resetSeeV42 s) p := by
    intro y c hc a d hd i hi
    have hc := (f.cfg y).symm.trans hc
    rw [f.reads y c hc a] at hd
    exact free y c hc a d hd i hi
  have same : resetSeeV42 (written s p b) = written (resetSeeV42 s) p b := rfl
  obtain ⟨⟨tpl, guard, upper, host, tbi, next⟩, early, back, mem⟩ := old
  refine ⟨⟨⟨tpl.fields, tpl.debug⟩, guard.walk (written_frame free), fun v c h => upper v c ((written_cfg v).symm.trans h),
    fun v c h => host v c ((written_cfg v).symm.trans h),
    fun v c lo h => tbi v c lo ((written_cfg v).symm.trans h), next⟩, ?_, ?_, ?_⟩
  · rw [same]; exact written_early early
  · rw [same]; exact written_backed free' back early.ready
  · rw [same]; exact ⟨mem.1, mem.2, IsaWitness.Release.Export.S3RebuildCfg.noAlignCheck_of_agree (a := resetSeeV42 s)
      (fun l _ => IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
        (l := l) (r := (resetSeeV42 s).regs) l (List.mem_singleton_self l))
      early.ready.el0 early.ready.noAArch32Above ⟨0, back.cfg 0⟩ mem.3⟩

theorem read_none {v : VA} (h : el0ReadPA? s v = none) : userMem s v = none := by
  unfold el0ReadPA? at h
  unfold userMem el0ReadByte?
  cases cfg : cfgAt s v with
  | none => rfl
  | some c =>
    rw [cfg] at h
    simp only [bind, Option.bind] at h ⊢
    cases walk : okResult (translate c (memOf s) { fetch := false, read := true, write := false, aligned := true } v) with
    | none => rfl
    | some r => rw [walk] at h; cases h

theorem separated (a : EntryY.AccessOK F k s) : Separated s :=
  fun v q lo got c hc d hd i hi => a.tables v q lo (.inl got) v c hc _ d hd i hi

theorem separated_written (free : NoTable s p) (a : EntryY.AccessOK F k s) : Separated (written s p b) := by
  intro v q lo got c hc d hd i hi
  have hc := (written_cfg v).symm.trans hc
  rw [(written_frame free).read] at got
  rw [written_walk free hc] at hd
  exact a.tables v q lo (.inl got) v c hc _ d hd i hi

theorem written_access (free : NoTable s p) (lowOf : ∀ v q, EntryY.translated s v q → v.getLsbD 55 = false) (apart : ∀ v, F v → ¬ EntryY.translated s v p)
    (a : EntryY.AccessOK F k s) : EntryY.AccessOK F k (written s p b) ∧
      ∀ v, F v → userMem (written s p b) v = userMem s v := by
  have f := written_frame (b := b) free
  have um : ∀ v, F v → userMem (written s p b) v = userMem s v := by
    intro v hv
    cases got : el0ReadPA? s v with
    | none => rw [read_none got, read_none ((f.read v).trans got)]
    | some q =>
      have ne : p ≠ q := fun e => apart v hv (.inl (e ▸ got))
      have lo := lowOf v q (.inl got)
      rw [rawRead (separated a) lo, rawRead (separated_written free a) lo, f.read, got]
      simp only [Option.bind_some, written_get ne]
  have tr (v q) : EntryY.translated (written s p b) v q ↔ EntryY.translated s v q := by
    unfold EntryY.translated; rw [f.read, f.write, f.fetch]
  have lb (v) (hv : F v) : EntryY.logicalByte k (written s p b) v = EntryY.logicalByte k s v := by
    change (userMem (written s p b) v <|> k.stored v) = (userMem s v <|> k.stored v)
    rw [um v hv]
  have away {v q} (hv : F v) (h : EntryY.translated s v q) : p ≠ q := fun e => apart v hv (e ▸ h)
  refine ⟨?_, um⟩
  exact {
    read := fun v q hv got => by
      rw [f.read] at got
      rw [um v hv, written_get (away hv (.inl got))]; exact a.read v q hv got
    fetch := fun v q hv got => a.fetch v q hv ((f.fetch v).symm.trans got)
    write := fun v q hv got => a.write v q hv ((f.write v).symm.trans got)
    ram := fun v q hv got => by
      have got := (tr v q).mp got
      obtain ⟨x, y, z⟩ := a.ram v q hv got
      obtain ⟨m, mp, pa, dev⟩ := z
      obtain ⟨n, mp', pa', dev'⟩ := f.mapped mp dev
      rw [lb v hv, written_get (away hv got)]
      exact ⟨⟨written_present x.1, x.2⟩, y, n, mp', pa'.trans pa, dev'⟩
    aliases := fun v w q hv got lo other =>
      a.aliases v w q hv ((f.write v).symm.trans got) lo ((tr w q).mp other)
    tags := fun v w q q' hv al x y => a.tags v w q q' hv al ((tr v q).mp x) ((tr w q').mp y)
    tables := fun v q lo got y c hc x d hd => by
      have hc := (written_cfg y).symm.trans hc
      rw [written_walk free hc] at hd
      exact a.tables v q lo ((tr v q).mp got) y c hc x d hd }

/-- **`Others` really happens.** Take any state of the thread in user mode that meets the conditions, and any address `x`
that the program itself can write, outside the declared memory. Somebody else may write any value `b` there. This
is a step `Others`, and the conditions still hold afterwards; that needs nothing more. If the program can also read at `x`,
in the same place and in ordinary memory, it reads `b` there afterwards. -/
theorem others_write {st : _root_.OSWitness.Machine.RunStep} {x : VA} (el : st.pre.regs.PSTATE.EL = 0#2)
    (config : entryConfig r P (MachineProfile entry) k st.pre) (out : ¬ TagClosed P x) (low : x.getLsbD 55 = false)
    (can : IsaWitness.Std.Leak.el0WritePA? st.pre x = some p) (post : st.post = written st.pre p b) :
    Others P (entryConfig r P (MachineProfile entry)) k st .environment k ∧
      (el0ReadPA? st.pre x = some p → isMMIO p = false → userMem st.post x = some b) := by
  have c := config
  unfold entryConfig EntryY.Config at c
  rw [ite_eq_left el] at c
  obtain ⟨⟨zero, profile⟩, access⟩ := c
  have free : NoTable st.pre p := fun y c hc a d hd i hi => access.tables x p low (.inr (.inl can)) y c hc a d hd i hi
  have apart : ∀ v, TagClosed P v → ¬ EntryY.translated st.pre v p := by
    intro v hv got
    have lo : v.getLsbD 55 = false := profile.replay.2.2.1.low got
    have alias : TagAlias x v := access.aliases x v p (.inr hv) can lo got
    exact out (closedAlias hv alias.symm)
  obtain ⟨access', bytes⟩ := written_access (b := b) free (fun _ _ => profile.replay.2.2.1.low) apart access
  refine ⟨⟨rfl, by rw [post]; rfl, ?_, ?_⟩, ?_⟩
  · intro v hv
    rw [post]
    change (userMem st.pre v <|> k.stored v) = (userMem (written st.pre p b) v <|> k.stored v)
    rw [bytes v hv]
  · intro _
    rw [post]
    unfold entryConfig EntryY.Config
    rw [ite_eq_left (show (written st.pre p b).regs.PSTATE.EL = 0#2 from el)]
    exact ⟨⟨zero, written_profile free profile⟩, access'⟩
  · intro got ram
    rw [post]
    rw [rawRead (separated_written free access) low, (written_frame free).read, got]
    simp [ram, written]

end CertiFFI.Card.Entry.Interrupted
end
