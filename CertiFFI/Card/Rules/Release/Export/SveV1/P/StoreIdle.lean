/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.StoreEntry
public import IsaWitness.ModelIface.Step.Export.SveV1.P.StoreIdle
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (RegisterExit RegisterRelease SelectedRelease TerminalExit byteExit executionFrame spFaultExit)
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
open IsaWitness.Std.SimdLength St1bBi IsaWitness.Std.SveV1.St1bBi
open IsaWitness.ModelIface.Step.SveV1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local instance] stepSupplier

theorem storeIdleSafe (x : Fields) (vl : Nat) (s : State) (phase : CycleExecReady s)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (mask : zeroMask x vl s.regs) :
    ∃ u, (finish x vl).run s = .ok () u ∧ u.mem = s.mem ∧ u.events = s.events ∧
      CycleExecReady u := by
  obtain ⟨u, eq, run⟩ := idleCut x vl s (zeroIdle mask)
  rcases run with ok | ⟨sp, bad, _⟩
  · refine ⟨u, ok, congrArg (·.mem) eq, congrArg (·.events) eq, ?_⟩
    exact IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (congrArg (·.regs) eq) phase
  · rcases safe with h | h
    · exact (h sp).elim
    · rw [h] at bad
      cases bad

theorem storeBiGuard {real : Type} [SailReal real] (a : Fields) (x : State)
    (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) (idle : guarded a (lengthAt x.regs).toNat x.regs) :
    RegisterRelease x DeltaKey.st1bBi.desc.see
      (__DecodeExecute (real := real) .__A64 (encode a)) := by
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
  have post : RegisterExit ((body b a).run s) ∧ TerminalExit x key.desc.see ((body b a).run s) := by
    apply byteExit (s := s) (idx := key.desc.see) (finish a) false b phase frame rfl matched
    intro _ u same
    have off : guarded a (lengthAt s.regs).toNat u.regs := by rw [same.1]; exact idle
    obtain ⟨v, eq, cut⟩ := guardedCut a _ u off
    have regs : v.regs = s.regs := (congrArg (·.regs) eq).trans same.1
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (t := v) regs seen
    rcases cut with ok | ⟨_, _, sp⟩
    · exact ⟨.normal v ok live, .normal v ok (fun _ => live.1.btt)⟩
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

theorem storeBiGuardSelected {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .st1bBi))
    (x : State) (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) (idle : guarded a (lengthAt x.regs).toNat x.regs) :
    SelectedRelease .st1bBi floor w x (__DecodeExecute (real := real) .__A64 w) := by
  subst w
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  exact ⟨storeBiGuard a x ready phase enc matched idle, mask, rank, selectedWord sel ready⟩

theorem storeBiIdle {real : Type} [SailReal real] (a : Fields) (x : State)
    (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) (idle : idleMask a (lengthAt x.regs).toNat x.regs) :
    RegisterRelease x DeltaKey.st1bBi.desc.see
      (__DecodeExecute (real := real) .__A64 (encode a)) :=
  storeBiGuard a x ready phase enc matched (.inl idle)

theorem storeBiIdleSelected {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .st1bBi))
    (x : State) (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs) (idle : idleMask a (lengthAt x.regs).toNat x.regs) :
    SelectedRelease .st1bBi floor w x (__DecodeExecute (real := real) .__A64 w) := by
  subst w
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  exact ⟨storeBiIdle a x ready phase enc matched idle, mask, rank, selectedWord sel ready⟩

end CertiFFI.Card.Rules.Std.SveV1
