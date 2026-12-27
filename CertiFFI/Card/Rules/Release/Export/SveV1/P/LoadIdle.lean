/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.SveV1.P.StoreIdle
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.LoadEntry
public import IsaWitness.ModelIface.Step.Export.SveV1.P.LoadIdle
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (RegisterExit RegisterRelease SelectedRelease TerminalExit byteExit executionFrame loadedPhase spFaultExit)
open IsaWitness.Std.SveV1.RegisterExit (normal taken undef)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.RegisterExit
open IsaWitness.Std.SveV1.TerminalExit
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength Ld1bBi
open IsaWitness.ModelIface.Step.SveV1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local instance] stepSupplier

open Bytes IsaWitness.Std.SimdAccess

theorem Ld1bBi.zeroIdle {x : Fields} {vl : Nat} {r : Regs}
    (h : zeroMask x vl r) : idleMask x vl r := by
  unfold zeroMask at h
  unfold idleMask
  rw [h, sve_anyActive_zero]


theorem loadIdleWrite {vl : Nat} (d : Fin 32) (v : BitVec vl) (s : State)
    [draw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
    [len : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
    (phase : CycleExecReady s) :
    ∃ t, (writeZ d v).run s = .ok () t ∧ t.mem = s.mem ∧ t.events = s.events ∧
      CycleExecReady t := by
  have commit (u : State) (same : GateFrame s u) :
      ∃ t, (SimdReg.store d (fun _ => v) vl).run u = .ok () t ∧
        t.mem = s.mem ∧ t.events = s.events ∧ CycleExecReady t := by
    obtain ⟨b, took⟩ := draw.undef_pure .bool trivial (nextLabel 514 u) (bumpState 514 u)
    simp only [SimdReg.store, SimdReg.storeWith, pr.run_choose, took]
    refine ⟨_, rfl, same.2.1, same.2.2.2, ?_⟩
    exact loadedPhase (IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (t := u) same.1 phase) (d := d) (v := SimdReg.updatedZValue u.regs._Z[d] v vl b) rfl
  simp only [writeZ, testRegs, pr.run_test]
  split <;> rw [len.lengthSetup_run] <;> exact commit _ (GateFrame.bumps _ _)

theorem loadIdleSafe (x : Fields) (vl : Nat) (s : State) (phase : CycleExecReady s)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (mask : zeroMask x vl s.regs) :
    ∃ u, (finish x vl).run s = .ok () u ∧ u.mem = s.mem ∧ u.events = s.events ∧
      CycleExecReady u := by
  obtain ⟨u, eq, run⟩ := guardedCut x vl s (.inl (CertiFFI.Card.Rules.Std.SveV1.Ld1bBi.zeroIdle mask))
  rcases run with ⟨v, ok⟩ | ⟨sp, bad, _⟩
  · have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (t := u) (congrArg (·.regs) eq) phase
    obtain ⟨t, done, mem, events, ready⟩ := loadIdleWrite (zt x) v u live
    exact ⟨t, ok.trans done, mem.trans (congrArg (·.mem) eq),
      events.trans (congrArg (·.events) eq), ready⟩
  · rcases safe with h | h
    · exact (h sp).elim
    · rw [h] at bad
      cases bad

theorem loadBiGuard {real : Type} [SailReal real] (a : Fields) (x : State)
    (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) (idle : guarded a (lengthAt x.regs).toNat x.regs) :
    RegisterRelease x DeltaKey.ld1bBi.desc.see
      (__DecodeExecute (real := real) .__A64 (encode a)) := by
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
  have post : RegisterExit ((body b a).run s) ∧ TerminalExit x key.desc.see ((body b a).run s) := by
    apply byteExit (s := s) (idx := key.desc.see) (finish a) false b phase frame rfl matched
    intro _ u same
    have off : guarded a (lengthAt s.regs).toNat u.regs := by rw [same.1]; exact idle
    obtain ⟨v, eq, cut⟩ := guardedCut a _ u off
    have regs : v.regs = s.regs := (congrArg (·.regs) eq).trans same.1
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (t := v) regs seen
    rcases cut with ⟨value, ok⟩ | ⟨_, _, sp⟩
    · obtain ⟨t, done, _, _, ready⟩ := loadIdleWrite (zt a) value v live
      exact ⟨.normal t (ok.trans done) ready, .normal t (ok.trans done) (fun _ => ready.1.btt)⟩
    · obtain ⟨z, err, ep, hb, ne⟩ := spFaultExit live (by rw [regs]; exact frame)
      exact ⟨.taken z (sp.trans err) ep, .taken z (sp.trans err) (fun _ => hb) ne⟩
  have actual : (__DecodeExecute (real := real) .__A64 (encode a) : SailM Unit) x =
      (body b a).run s := by
    rw [decodeNoRetry _ x phase, run]
    intro e u err
    rw [run] at err
    cases post.1 with
    | normal _ eq _ => rw [eq] at err; cases err
    | undef _ eq _ => rw [eq] at err; cases err; exact .inl rfl
    | taken _ eq _ => rw [eq] at err; cases err; exact .inr rfl
  have term := actual.symm ▸ post.2
  obtain ⟨⟨safe, retry⟩, kept⟩ := IsaWitness.Std.SveV1.TerminalExit.release
    (m := __DecodeExecute (real := real) .__A64 (encode a)) term
  exact ⟨actual.symm ▸ post.1, term, safe, retry, kept⟩

theorem loadBiGuardSelected {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .ld1bBi))
    (x : State) (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) (idle : guarded a (lengthAt x.regs).toNat x.regs) :
    SelectedRelease .ld1bBi floor w x (__DecodeExecute (real := real) .__A64 w) := by
  subst w
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  exact ⟨loadBiGuard a x ready phase enc matched idle, mask, rank, selectedWord sel ready⟩

theorem loadBiIdle {real : Type} [SailReal real] (a : Fields) (x : State)
    (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) (idle : idleMask a (lengthAt x.regs).toNat x.regs) :
    RegisterRelease x DeltaKey.ld1bBi.desc.see
      (__DecodeExecute (real := real) .__A64 (encode a)) :=
  loadBiGuard a x ready phase enc matched (.inl idle)

theorem loadBiIdleSelected {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .ld1bBi))
    (x : State) (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) (idle : idleMask a (lengthAt x.regs).toNat x.regs) :
    SelectedRelease .ld1bBi floor w x (__DecodeExecute (real := real) .__A64 w) := by
  subst w
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  exact ⟨loadBiIdle a x ready phase enc matched idle, mask, rank, selectedWord sel ready⟩

end CertiFFI.Card.Rules.Std.SveV1
