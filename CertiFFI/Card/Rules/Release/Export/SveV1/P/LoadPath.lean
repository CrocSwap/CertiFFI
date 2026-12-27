/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.LoadPathDefs
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.StorePath
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.LoadIdle
public import IsaWitness.ModelIface.Step.Export.SveV1.P.LoadIdle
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
open CertiFFI.Card.Rules.Std.SveV1.StoreOutcome
open CertiFFI.Card.Rules.Std.SveV1.StoreTerminal
open IsaWitness.Std.SveV1.TerminalExit
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength Ld1bBi Bytes
open IsaWitness.ModelIface.Step.SveV1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local instance] stepSupplier

open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

theorem loadBiPath {real : Type} [SailReal real] (a : Fields) (x : State)
    (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (encode a)
    let s := {x with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs}
    RegisterRelease x DeltaKey.ld1bBi.desc.see m ∨
      ∃ u, GateFrame s u ∧ CycleExecReady u ∧
        (__DecodeA64 (real := real) x.regs._PC.toNat (encode a) : SailM Unit) x =
          (finish a (lengthAt x.regs).toNat).run u := by
  dsimp only
  let key := DeltaKey.ld1bBi
  let s : State := {x with regs := Register.SEE.set key.desc.see x.regs}
  let b := featureAt x.regs .FEAT_BTI
  let body := IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.body
  let c := IsaWitness.Forms.Impl.EodCases.caseB body key.desc.see [] b
  have hc : c ∈ IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.program.cases := by
    unfold c body IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.program
    unfold IsaWitness.Forms.Impl.EodCases.cases
    cases b <;> simp <;> first | exact .inl rfl | exact .inr rfl
  have ctx : c.ctx.Holds x.regs := by
    intro atom ha
    change atom ∈ [Atom.feature .FEAT_BTI b] at ha
    rw [List.mem_singleton.mp ha]
    simp [Atom.holds, b]
  have run : (__DecodeA64 (real := real) x.regs._PC.toNat (encode a) : SailM Unit) x =
      (body b a).run s := ld1bBiStep c hc real a _ x ready ctx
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

theorem loadBiOutcome {real : Type} [SailReal real] (a : Fields) (x : State)
    (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (normal : ∀ u : State, u.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
      CycleExecReady u → StoreOutcome (finish a (lengthAt x.regs).toNat).run u) :
    StoreOutcome (__DecodeExecute (real := real) .__A64 (encode a)) x := by
  rcases loadBiPath (real := real) a x ready phase enc matched with post | ⟨u, same, live, raw⟩
  · exact (CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome post).1
  have done := normal u same.1 live
  apply done.move
  exact (Decode.decodeExecute_eq_of_noSee _ x phase.1.off
    (by rw [raw]; exact done.2.1)).trans raw

theorem loadBiQuery {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .ld1bBi))
    (x : State) (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (walk : (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      ¬ idleMask a (lengthAt x.regs).toNat x.regs →
      let vl := (lengthAt x.regs).toNat
      ∀ t : State, t.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
        t.mem = x.mem → t.events = x.events → t.tags = x.tags → CycleExecReady t →
        ∀ (u : State) (init : BitVec vl) (data : BitVec 8) (acc : AccessDescriptor),
          u.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
          u.mem = x.mem → u.events = x.events → CycleExecReady u →
          let m := (loadWalk a vl x.regs init data acc).run
          (finish a vl).run t = m u → StoreOutcome m u ∧ StoreTerminal m u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 w
    active w floor .ld1bBi = true ∧
    WordResult (inventory IsaWitness.Forms.Impl.Forms.Sve.bytePrograms .ld1bBi) w x ∧
    StoreOutcome m x ∧ StoreTerminal m x := by
  subst w
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  refine ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr mask, decide_eq_true rank⟩,
    selectedWord sel ready, ?_⟩
  by_cases guard : guarded a (lengthAt x.regs).toNat x.regs
  · exact CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome (loadBiGuard (real := real) a x ready phase enc matched guard)
  have safe : a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false := by
    by_cases sp : a.rn.toNat = 31
    · right
      cases bad : LdstKit.spBad x.regs
      · rfl
      · exact (guard (.inr ⟨sp, bad⟩)).elim
    · exact .inl sp
  rcases loadBiPath (real := real) a x ready phase enc matched with post | ⟨u, same, live, raw⟩
  · exact CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome post
  let vl := (lengthAt x.regs).toNat
  obtain ⟨v, seed, init, data, fr, split⟩ := finishCut a vl u
  rcases split with cut | ⟨sp, bad, _⟩
  · have regs : v.regs = u.regs := congrArg (·.regs) fr
    have mem : v.mem = u.mem := congrArg (·.mem) fr
    have events : v.events = u.events := congrArg (·.events) fr
    have readyV := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs live
    let acc := Bytes.accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed u.regs
    have step : (finish a vl).run u = (loadWalk a vl x.regs init data acc).run v := by
      rw [cut]
      unfold loadWalk acc
      rw [same.1]
      rfl
    obtain ⟨out, terminal⟩ := walk safe (fun idle => guard (.inl idle)) u same.1
      same.2.1 same.2.2.2 same.2.2.1 live v init data acc (regs.trans same.1)
      (mem.trans same.2.1) (events.trans same.2.2.2) readyV step
    have path := raw.trans step
    have actual := (Decode.decodeExecute_eq_of_noSee (real := real) (encode a) x phase.1.off
      (by rw [path]; exact out.2.1)).trans path
    exact ⟨out.move actual, terminal.move actual (fun _ => readyV.1.btt)⟩
  · rw [same.1] at bad
    exact (guard (.inr ⟨sp, bad⟩)).elim

theorem loadBiWalk {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .ld1bBi))
    (x : State) (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (walk : (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      ¬ idleMask a (lengthAt x.regs).toNat x.regs →
      let vl := (lengthAt x.regs).toNat
      ∀ t : State, t.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
        CycleExecReady t →
        ∀ (u : State) (init : BitVec vl) (data : BitVec 8) (acc : AccessDescriptor),
          u.regs = t.regs →
          u.mem = t.mem → u.events = t.events → CycleExecReady u →
          let m := (loadWalk a vl x.regs init data acc).run
          (finish a vl).run t = m u → StoreOutcome m u ∧ StoreTerminal m u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 w
    active w floor .ld1bBi = true ∧
    WordResult (inventory IsaWitness.Forms.Impl.Forms.Sve.bytePrograms .ld1bBi) w x ∧
    StoreOutcome m x ∧ StoreTerminal m x := by
  apply loadBiQuery a eq sel x ready phase enc matched
  intro safe active vl t regs mem events _ live u init data acc hr hm he readyU
  exact walk safe active t regs live u init data acc (hr.trans regs.symm)
    (hm.trans mem.symm) (he.trans events.symm) readyU

theorem loadBiReach {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (sel : select w floor = some (.extra .ld1bBi)) (matched : MatchesChipFull gb10 s.regs) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 w
    active w floor .ld1bBi = true ∧
    WordResult (inventory IsaWitness.Forms.Impl.Forms.Sve.bytePrograms .ld1bBi) w x ∧
    StoreOutcome m x ∧ StoreTerminal m x := by
  have h := loadBiFetch (real := real) H reach sel matched
  exact ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h.mask, decide_eq_true h.rank⟩,
    h.word, CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome h.toRegisterRelease⟩

end CertiFFI.Card.Rules.Std.SveV1
