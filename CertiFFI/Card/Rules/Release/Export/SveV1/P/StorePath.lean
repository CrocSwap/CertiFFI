/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.StorePathDefs
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.StoreIdle
public import IsaWitness.ModelIface.Step.Export.SveV1.P.StoreIdle
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (RegisterExit RegisterRelease TerminalExit beforeTerminal bodyExit bytePath executionFrame)
open IsaWitness.Std.SveV1.RegisterExit (normal taken undef)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.RegisterExit
open IsaWitness.Std.SveV1.RegisterRelease
open IsaWitness.Std.SveV1.SelectedRelease
open IsaWitness.Std.SveV1.TerminalExit
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength St1bBi IsaWitness.Std.SveV1.St1bBi
open IsaWitness.ModelIface.Step.SveV1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local instance] stepSupplier

open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

theorem storeBiPath {real : Type} [SailReal real] (a : Fields) (x : State)
    (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (encode a)
    let s := {x with regs := Register.SEE.set DeltaKey.st1bBi.desc.see x.regs}
    RegisterRelease x DeltaKey.st1bBi.desc.see m ∨
      ∃ u, GateFrame s u ∧ CycleExecReady u ∧
        (__DecodeA64 (real := real) x.regs._PC.toNat (encode a) : SailM Unit) x =
          (finish a (lengthAt x.regs).toNat).run u := by
  dsimp only
  let key := DeltaKey.st1bBi
  let s : State := {x with regs := Register.SEE.set key.desc.see x.regs}
  let b := featureAt x.regs .FEAT_BTI
  let body := IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body
  let c := IsaWitness.Forms.Impl.EodCases.caseB body key.desc.see [] b
  have hc : c ∈ IsaWitness.Forms.Impl.Forms.Sve.St1bBi.program.cases := by
    unfold c body IsaWitness.Forms.Impl.Forms.Sve.St1bBi.program
    unfold IsaWitness.Forms.Impl.EodCases.cases
    cases b <;> simp <;> first | exact .inl rfl | exact .inr rfl
  have ctx : c.ctx.Holds x.regs := by
    intro atom ha
    change atom ∈ [Atom.feature .FEAT_BTI b] at ha
    rw [List.mem_singleton.mp ha]
    simp [Atom.holds, b]
  have run : (__DecodeA64 (real := real) x.regs._PC.toNat (encode a) : SailM Unit) x =
      (body b a).run s := st1bBiStep c hc real a _ x ready ctx
  have cfg : ReadyBtiStep.ExecutionConfig x.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have frame := executionFrame cfg enc matched
  have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see phase
  rcases bytePath (finish a) false b s matched with ⟨v, same, path, pre⟩ | ⟨_, u, same, cut⟩
  · left
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (t := v) same.1 seen
    have config : ExecFrame v.regs := by rw [same.1]; exact frame
    have out : RegisterExit ((body b a).run s) := bodyExit live config path
    have term : TerminalExit x key.desc.see ((body b a).run s) :=
      beforeTerminal ⟨phase.1.off, phase.1.user⟩ frame phase.2.2.1 same.1 pre
    have actual : (__DecodeExecute (real := real) .__A64 (encode a) : SailM Unit) x =
        (body b a).run s := by
      apply Eq.trans _ run
      apply decodeNoRetry _ x phase
      intro e y err
      rw [run] at err
      cases out with
      | normal _ eq _ => rw [eq] at err; cases err
      | undef _ eq _ => rw [eq] at err; cases err; exact .inl rfl
      | taken _ eq _ => rw [eq] at err; cases err; exact .inr rfl
    have result := actual.symm ▸ term
    obtain ⟨⟨clean, retry⟩, kept⟩ := IsaWitness.Std.SveV1.TerminalExit.release
      (m := __DecodeExecute (real := real) .__A64 (encode a)) result
    exact ⟨actual.symm ▸ out, result, clean, retry, kept⟩
  · have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (t := u) same.1 seen
    exact .inr ⟨u, same, live, run.trans cut⟩

theorem RegisterRelease.storeOutcome {s : State} {idx : Int} {m : SailM Unit}
    (release : RegisterRelease s idx m) : StoreOutcome m s ∧ StoreTerminal m s := by
  refine ⟨⟨?_, release.noSee, ?_⟩, release.noME, release.noSee, release.keeps⟩
  · intro b t bad
    cases release.outcome with
    | normal _ eq _ | undef _ eq _ | taken _ eq _ => rw [eq] at bad; cases bad
  · cases release.outcome with
    | normal _ eq live | undef _ eq live | taken _ eq live => rw [eq]; exact live

theorem StoreOutcome.move {s t : State} {m q : SailM Unit}
    (post : StoreOutcome m s) (eq : q t = m s) : StoreOutcome q t := by
  refine ⟨fun b z bad => post.1 b z (eq.symm.trans bad), ?_⟩
  rw [eq]
  exact post.2

theorem StoreTerminal.move {s t : State} {m q : SailM Unit}
    (post : StoreTerminal m s) (eq : q t = m s)
    (btt : BttNotReset t.regs → BttNotReset s.regs) : StoreTerminal q t := by
  refine ⟨?_, ?_, ?_⟩
  · unfold NoME
    rw [eq]
    exact post.1
  · rw [eq]
    exact post.2.1
  · intro ok
    rw [eq]
    exact post.2.2 (btt ok)

theorem storeBiOutcome {real : Type} [SailReal real] (a : Fields) (x : State)
    (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (normal : ∀ u : State, u.regs = Register.SEE.set DeltaKey.st1bBi.desc.see x.regs →
      CycleExecReady u → StoreOutcome (finish a (lengthAt x.regs).toNat).run u) :
    StoreOutcome (__DecodeExecute (real := real) .__A64 (encode a)) x := by
  rcases storeBiPath (real := real) a x ready phase enc matched with post | ⟨u, same, live, raw⟩
  · exact (CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome post).1
  have done := normal u same.1 live
  apply done.move
  exact (Decode.decodeExecute_eq_of_noSee _ x phase.1.off
    (by rw [raw]; exact done.2.1)).trans raw

theorem storeBiQuery {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .st1bBi))
    (x : State) (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (walk : (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      ¬ idleMask a (lengthAt x.regs).toNat x.regs →
      ∀ (u : State) (seed : AccessDescriptor),
        u.regs = Register.SEE.set DeltaKey.st1bBi.desc.see x.regs →
        u.mem = x.mem → u.events = x.events → CycleExecReady u →
        let m := (activeWalk a (lengthAt x.regs).toNat x.regs seed).run
        StoreOutcome m u ∧ StoreTerminal m u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 w
    active w floor .st1bBi = true ∧
    WordResult (inventory IsaWitness.Forms.Impl.Forms.Sve.bytePrograms .st1bBi) w x ∧
    StoreOutcome m x ∧ StoreTerminal m x := by
  subst w
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  refine ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr mask, decide_eq_true rank⟩,
    selectedWord sel ready, ?_⟩
  by_cases guard : guarded a (lengthAt x.regs).toNat x.regs
  · exact CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome (storeBiGuard (real := real) a x ready phase enc matched guard)
  have safe : a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false := by
    by_cases sp : a.rn.toNat = 31
    · right
      cases bad : LdstKit.spBad x.regs
      · rfl
      · exact (guard (.inr ⟨sp, bad⟩)).elim
    · exact .inl sp
  rcases storeBiPath (real := real) a x ready phase enc matched with post | ⟨u, same, live, raw⟩
  · exact CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome post
  obtain ⟨v, seed, regs, mem, events, cut⟩ :=
    activeCut a (lengthAt x.regs).toNat u (by rw [same.1]; exact safe)
  have readyV := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs live
  obtain ⟨out, terminal⟩ := walk safe (fun idle => guard (.inl idle)) v seed
    (regs.trans same.1) (mem.trans same.2.1) (events.trans same.2.2.2) readyV
  rw [same.1] at cut
  have path : (__DecodeA64 (real := real) x.regs._PC.toNat (encode a) : SailM Unit) x =
      (activeWalk a (lengthAt x.regs).toNat x.regs seed).run v := raw.trans cut
  have actual := (Decode.decodeExecute_eq_of_noSee (real := real) (encode a) x phase.1.off
    (by rw [path]; exact out.2.1)).trans path
  exact ⟨out.move actual, terminal.move actual (fun _ => readyV.1.btt)⟩

theorem storeBiWalk {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .st1bBi))
    (x : State) (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (walk : (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      ¬ idleMask a (lengthAt x.regs).toNat x.regs →
      ∀ (t u : State) (seed : AccessDescriptor),
        t.regs = Register.SEE.set DeltaKey.st1bBi.desc.see x.regs →
        CycleExecReady t → u.regs = t.regs → u.mem = t.mem → u.events = t.events →
        CycleExecReady u →
        let m := (activeWalk a (lengthAt x.regs).toNat t.regs seed).run
        StoreOutcome m u ∧ StoreTerminal m u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 w
    active w floor .st1bBi = true ∧
    WordResult (inventory IsaWitness.Forms.Impl.Forms.Sve.bytePrograms .st1bBi) w x ∧
    StoreOutcome m x ∧ StoreTerminal m x := by
  apply storeBiQuery a eq sel x ready phase enc matched
  intro safe active u seed regs _ _ live
  have pass := walk safe active u u seed regs live rfl rfl rfl live
  rw [regs] at pass
  exact pass

theorem storeBiReach {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (sel : select w floor = some (.extra .st1bBi)) (matched : MatchesChipFull gb10 s.regs) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 w
    active w floor .st1bBi = true ∧
    WordResult (inventory IsaWitness.Forms.Impl.Forms.Sve.bytePrograms .st1bBi) w x ∧
    StoreOutcome m x ∧ StoreTerminal m x := by
  have h := storeBiFetch (real := real) H reach sel matched
  exact ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h.mask, decide_eq_true h.rank⟩,
    h.word, CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome h.toRegisterRelease⟩

end CertiFFI.Card.Rules.Std.SveV1
