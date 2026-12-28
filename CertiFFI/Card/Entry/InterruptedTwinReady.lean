/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinStart
public import IsaWitness.Release.Export.TwoRunEntryInterruptedTwinShape
public import CertiFFI.Card.Execution.Memory.Translation.AsyncMaintained
public import IsaWitness.Release.Export.TwoRunEntryFetch

/-! The twin stands ready at the first instruction. The conditions on the real start speak about its registers and about
the content of the code bytes. The page of the first instruction may be absent there. -/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate (Cfg cfgAt memOf translate isMMIO okResult el0ReadPA? el0FetchPA? el0ReadByte?)
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary KitMem
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open OSWitness.Deploy.Execution.Assumptions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.FormInventory.formsOpen
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The registers of the real start are those of a thread that is about to run its next instruction. -/
structure Poised (s : State) : Prop where
  quiet : QuietPend s.regs
  next : ArmFull.Register.BTypeNext.get (seeReset s).regs = 0#2
  scope : CfgScope (seeReset s)
  emulator : ModelEmulatorOff (seeReset s)
  counts : userP (seeReset s)
  branch : s.regs.PSTATE.BTYPE = 0#2 ∨ fetchGuarded s s.regs._PC = false

/-- The word `w` of the code lies at `p`: its four bytes have this content, in memory or kept by Linux. -/
structure WordThere (F : VA → Prop) (k : LinuxK) (s : State) (x : VA → Bool) (p : VA) (w : BitVec 32) : Prop where
  aligned : p.toNat % 4 = 0
  static : LineCert.WordStatic w
  bytes : ∃ img : Nat → BitVec 8, codeWord (img 0) (img 1) (img 2) (img 3) = w ∧
    ∀ i < 4, Interrupt.content k s (p + BitVec.ofNat 64 i) = some (img i)
  place : ∀ i < 4, F (p + BitVec.ofNat 64 i) ∧ (p + BitVec.ofNat 64 i).getLsbD 55 = false ∧
    x (p + BitVec.ofNat 64 i) = true
  range : ∀ i < 4, ∀ c, cfgAt s (p + BitVec.ofNat 64 i) = some c →
    c.vaOutOfRange fetchAccess (p + BitVec.ofNat 64 i) = false ∧
      c.vaOutOfRange ⟨false, true, false, true⟩ (p + BitVec.ofNat 64 i) = false

variable {F P Page : VA → Prop} {k : LinuxK} {s t : State} {place : VA → Nat}
  {w x : VA → Bool} {Table : Nat → Prop} {v p : VA} {E : Env} {pc : VA} {wd : BitVec 32}

theorem Built.backed (h : Built F k s t Page place w x Table) (v : VA) : IsaWitness.Release.Export.CodeFetchView.FetchBacked t v :=
  fun c cfg a ha i hi => h.tableRam _ (h.reads v c _ cfg a ha i hi)

/-- The code word can be fetched in the twin. -/
theorem Built.word (h : Built F k s t Page place w x Table) (good : DataMemoryBacked (resetSeeV42 s))
    (o : WordThere F k s x p wd) : FetchAt t p wd := by
  obtain ⟨img, word, bytes⟩ := o.bytes
  refine ⟨o.aligned, o.static, img, Step.CodeImg.seeReset.mpr ?_, word⟩
  intro i hi
  obtain ⟨hv, low, ex⟩ := o.place i hi
  obtain ⟨c, cfg⟩ : ∃ c, cfgAt s (p + BitVec.ofNat 64 i) = some c := by
    have := good.cfg (p + BitVec.ofNat 64 i)
    exact Option.isSome_iff_exists.mp (by rw [← (WalkFrame.reset s).cfg]; exact this)
  obtain ⟨rf, rd⟩ := o.range i hi c cfg
  have pg := h.covers _ hv low
  refine ⟨?_, ?_, h.backed _⟩
  · have got := h.readAt hv low cfg rd
    have ram := h.ram _ pg
    obtain ⟨b, mem, real⟩ := h.bytes _ hv low
    have e : b = img i := Option.some.inj (real.symm.trans (bytes i hi))
    have r : userMem t (p + BitVec.ofNat 64 i) = some b := by
      rw [rawRead h.tables.sep low, got]
      simp only [Option.bind_some, ram.2, Bool.false_eq_true, ite_false, mem]
    rw [← e]; exact r
  · obtain ⟨at', n, g, hit, _⟩ := h.hit _ c fetchAccess low ((h.cfg _).trans cfg) pg rf (fun _ => ex)
      (fun f => by cases f)
    unfold fetchAccess at hit
    simp [el0FetchPA?, (h.cfg _).trans cfg, okResult, hit]

/-- The twin is ready at the first instruction of the code. -/
theorem Built.at (h : Built (TagClosed P) k s t Page place w x Table) (e : Entry P k s) (q : Poised s)
    (here : s.regs._PC = pc) (first : E.code pc wd)
    (code : ∀ p w', E.code p w' → WordThere (TagClosed P) k s x p w') : At E pc t := by
  have regs : t.regs = s.regs := by rw [h.same]
  have rr : (seeReset t).regs = (seeReset s).regs := by unfold seeReset; rw [regs]
  have old := (MachineProfile.ofEntry (s := s) e.chip e.os e.run e.host.1 e.host.2.1 e.host.2.2
    (e.core.facts.get (by simp [claimRows])) (e.core.facts.get (by simp [claimRows]))
    (e.core.facts.get (by simp [claimRows])) q.next).2
  have prof := h.profile old
  have up := h.upper old.replay.2.2.1
  have pcT : (seeReset t).regs._PC = pc := by rw [rr]; exact here
  have all : ∀ p w', E.code p w' → FetchAt t p w' := fun p w' c => h.word old.backing (code p w' c)
  obtain ⟨al, st, img, im, word⟩ := all pc wd first
  have cw : CodeAtPC (seeReset t) pc (img 0) (img 1) (img 2) (img 3) := by
    have := im.codeAt (k := 0) (by decide)
    simpa using this
  have back : ∀ i < 4, IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset t) (pc + BitVec.ofNat 64 i) := fun i hi => (im i hi).2.2
  have rdy := prof.early.ready
  obtain ⟨c, cfg⟩ := Option.isSome_iff_exists.mp (prof.backing.cfg (seeReset t).regs._PC)
  have cs : cfgAt s s.regs._PC = some c := by
    have := ((WalkFrame.reset t).cfg _).symm.trans cfg
    rw [h.cfg, rr] at this; exact this
  have cfg : cfgAt (seeReset t) (seeReset t).regs._PC = some c := cfg
  have oa := IsaWitness.Release.Export.TwoRunEntryFetch.outputWidth cs
  have ce : CycleExecReady (seeReset t) :=
    ⟨⟨rdy.cfg.debugOff, ⟨rdy.el0, rdy.aarch64, rdy.noAArch32Above, rdy.securityEncoding, rdy.aa64el0,
       rdy.census.pmuCounters⟩, rdy.cfg.cycleReady, prof.early.noReset⟩, prof.early.ns⟩
  have b0 := back 0 (by decide)
  simp only [BitVec.add_zero] at b0
  obtain ⟨acc, ha, scope⟩ := IsaWitness.Release.Export.SvebM1b.fetchScopeAt ce cfg (by rw [pcT] at cfg ⊢; exact b0 c cfg)
  rw [← word] at st
  obtain ⟨cls, l, i, e', k', retry, _, _⟩ := st
  have N : NextWordFacts fullInventory (seeReset t) (img 0) (img 1) (img 2) (img 3) :=
    ⟨⟨c, acc, ha, scope, oa⟩, by rw [pcT]; exact al, by rw [pcT]; exact cw, cls, l, i, e', k', retry⟩
  have start := S3RebuildStart.start_of_entry (real := Rat) (s := t) (IsaWitness.Std.Release.ChipPremises.of_regs_eq e.chip rr)
    (CertiFFI.Card.Execution.Std.Release.OsMaintainedPremises.of_regs_eq e.os rr e.run.el0 rdy.cfg.debugOff prof.backing)
    ⟨rdy.el0, rdy.aarch64, rdy.seeClean, rdy.noTx, prof.early.noReset, prof.early.legal⟩
    (by unfold CfgScope; rw [rr]; exact q.scope) (by unfold ModelEmulatorOff; rw [rr]; exact q.emulator)
    (by unfold userP; rw [rr]; exact q.counts) N
    (fun on => by
      have no := e.core.facts.get (show (ArmFull.Feature.FEAT_LS64, false) ∈ claimRows by simp [claimRows])
      rw [rr] at on
      exact absurd (no.symm.trans on) (by decide))
    (fun _ _ x => x)
  rw [word] at start
  have bt : BranchOk t := by
    unfold BranchOk
    rw [regs]
    refine q.branch.imp id fun g => ?_
    have fx : (el0FetchGuarded? t pc).isSome := by
      obtain ⟨hv, low, ex⟩ := (code pc wd first).place 0 (by decide)
      have rg := ((code pc wd first).range 0 (by decide) c)
      simp only [BitVec.add_zero] at hv low ex rg
      rw [here] at cs
      obtain ⟨_, _, _, hit, _⟩ := h.hit _ c fetchAccess low ((h.cfg _).trans cs) (h.covers _ hv low) (rg cs).1
        (fun _ => ex) (fun f => by cases f)
      simp [el0FetchGuarded?, (h.cfg _).trans cs, IsaWitness.Release.Export.Entry.Interrupted.TwinShape.guarded_of hit]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp fx
    have m := h.guard pc b hb
    rw [here] at g ⊢
    rw [hb, ← m, g]
  have sep : ReadDescDisjoint (seeReset t) := by
    intro x y c pa hc hx a ha i hi
    have hc := ((WalkFrame.reset t).cfg _).symm.trans hc
    have hx : el0ReadPA? t x = some pa := by rw [← (WalkFrame.reset t).read]; exact hx
    exact h.tables x pa (up.low (.inl hx)) (.inl hx) y c hc _ a ha i hi
  exact ⟨regs ▸ here, wd, first, ⟨regs ▸ here, rdy.el0, regs ▸ q.quiet, by rw [rr]; exact q.next, al,
    ⟨img 0, img 1, img 2, img 3, word, cw⟩, back, start⟩,
    (fun d hd => by
      have hd : cfgAt (seeReset t) (seeReset t).regs._PC = some d := hd
      rw [cfg] at hd; cases hd; exact oa), bt, sep, all⟩

end CertiFFI.Card.Entry.Interrupted
end
