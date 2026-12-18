/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Terminal
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Decode
import IsaWitness.ModelIface.Core.Export.ModelFacts
public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.UserView IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.ModelIface.Step.SveV1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open IsaWitness.Std.Regime

theorem gb10EL3 {r : Regs} (matched : MatchesChipFull gb10 r) : haveEL r EL3 = true := by
  have h : featureAt r .FEAT_AA64EL3 = true := by
    obtain ⟨i, coreMatch, _⟩ := matched
    apply coreMatch.2.2
    change (core i).implemented .FEAT_AA64EL3 = some true
    unfold core
    split <;> rfl
  change (featureAt r .FEAT_AA64EL3 || featureAt r .FEAT_AA32EL3) = true
  rw [h]; rfl

theorem TerminalExit.noSee {s : State} {idx : Int}
    {result : EStateM.Result (Sail.Error exception) State Unit}
    (post : TerminalExit s idx result) : Decode.NoSee result := by
  cases post with
  | normal _ h _ => rw [h]; trivial
  | undef _ h _ => rw [h]; rfl
  | taken _ h _ _ => rw [h]; rfl

theorem TerminalExit.release {s : State} {idx : Int} {m : SailM Unit}
    (post : TerminalExit s idx (m s)) :
    (NoME m s ∧ Decode.NoSee (m s)) ∧ KeepsBtt m s := by
  haveI := stepSupplier
  refine ⟨⟨noME_iff.2 ?_, post.noSee⟩, ?_⟩
  · intro e u err
    cases post with
    | normal _ h _ => rw [h] at err; cases err
    | undef _ h _ => rw [h] at err; cases err; exact ⟨_, rfl⟩
    | taken _ h _ _ => rw [h] at err; cases err; exact ⟨_, rfl⟩
  · intro start
    cases post with
    | normal _ h btt => rw [h]; exact btt start
    | taken _ h btt _ => rw [h]; exact btt start
    | undef t h same =>
      rw [h]
      change BttNotReset t.regs
      rw [same]
      exact start

theorem terminalDecode {real : Type} [SailReal real] {k : DeltaKey}
    (p : Program k) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body k.desc.see [])
    (x : p.Fields) (s : State) (ready : Ready k s) (off : Debug.Off s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (path : ∀ b (t : State), MatchesChipFull gb10 t.regs → BeforeEntry t ((body b x).run t)) :
    TerminalExit s k.desc.see
      ((__DecodeExecute (real := real) .__A64 (p.encode x) : SailM Unit) s) := by
  haveI := stepSupplier
  let t : State := {s with regs := Register.SEE.set k.desc.see s.regs}
  let b := featureAt s.regs .FEAT_BTI
  let c := IsaWitness.Forms.Impl.EodCases.caseB body k.desc.see [] b
  have mem : c ∈ p.cases := by
    rw [casesEq]
    unfold c IsaWitness.Forms.Impl.EodCases.cases
    cases b <;> simp
  have ctx : c.ctx.Holds s.regs := by
    intro a ha
    change a ∈ [Atom.feature .FEAT_BTI b] at ha
    rw [List.mem_singleton.mp ha]
    simp [Atom.holds, b]
  have run : (__DecodeA64 (real := real) s.regs._PC.toNat (p.encode x) : SailM Unit) s =
      (body b x).run t := step c mem real x _ s ready ctx
  have cfg : ReadyBtiStep.ExecutionConfig s.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have user : Debug.UserCtx s :=
    ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.securityEncoding, ready.aa64el0,
      ready.census.pmuCounters⟩
  have post := beforeTerminal (idx := k.desc.see) ⟨off, user⟩ (executionFrame cfg enc matched)
    (gb10EL3 matched) rfl (path b t matched)
  rw [Decode.decodeExecute_eq_of_noSee _ s off, run]
  · exact post
  · rw [run]; exact post.noSee

theorem cntbTerminal {real : Type} [SailReal real] (x : Cntb.Fields) (s : State)
    (ready : Ready .cntb s) (off : Debug.Off s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    TerminalExit s (DeltaKey.cntb.desc.see)
      ((__DecodeExecute (real := real) .__A64 (Cntb.encode x) : SailM Unit) s) := by
  refine terminalDecode Cntb.program cntbStep IsaWitness.Forms.Impl.Forms.Sve.Cntb.body
    rfl x s ready off enc matched ?_
  intro b t h
  exact gateBeforeEntry t t rfl (Cntb.finish x.imm4 x.pattern x.rd) b
    (gb10_sve h) (gb10_noSME h) (cntbReturns _ _ _)

theorem dupTerminal {real : Type} [SailReal real] (x : Dup.Fields) (s : State)
    (ready : Ready .dup s) (off : Debug.Off s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    TerminalExit s (DeltaKey.dup.desc.see)
      ((__DecodeExecute (real := real) .__A64 (Dup.encode x) : SailM Unit) s) := by
  refine terminalDecode Dup.program dupStep IsaWitness.Forms.Impl.Forms.Sve.Dup.body
    rfl x s ready off enc matched ?_
  intro b t h
  exact lengthBeforeEntry (fun vl => IsaWitness.Std.SveV1.Dup.finish (Dup.destination x) vl
    (Dup.width x) x.rn) b t (gb10_sve h)
    (gb10_noSME h) (fun _ => dupReturns _ _ _ _)

theorem ptrueTerminal {real : Type} [SailReal real] (x : Ptrue.Fields) (s : State)
    (ready : Ready .ptrue s) (off : Debug.Off s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    TerminalExit s (DeltaKey.ptrue.desc.see)
      ((__DecodeExecute (real := real) .__A64 (Ptrue.encode x) : SailM Unit) s) := by
  refine terminalDecode Ptrue.program ptrueStep IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body
    rfl x s ready off enc matched ?_
  intro b t h
  exact lengthBeforeEntry (fun vl => IsaWitness.Std.SveV1.Ptrue.finish (Ptrue.destination x) vl
    (Ptrue.width x) x.pattern) b t (gb10_sve h)
    (gb10_noSME h) (fun _ => ptrueReturns _ _ _ _)

theorem whileloTerminal {real : Type} [SailReal real] (x : Whilelo.Fields) (s : State)
    (ready : Ready .whilelo s) (off : Debug.Off s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    TerminalExit s (DeltaKey.whilelo.desc.see)
      ((__DecodeExecute (real := real) .__A64 (Whilelo.encode x) : SailM Unit) s) := by
  refine terminalDecode Whilelo.program whileloStep IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body
    rfl x s ready off enc matched ?_
  intro b t h
  exact lengthBeforeEntry (fun vl => IsaWitness.Std.SveV1.Whilelo.finish (Whilelo.destination x) vl
    (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm) b t (gb10_sve h)
    (gb10_noSME h) (fun _ => whileloReturns _ _ _ _ _ _)

end CertiFFI.Card.Rules.Std.SveV1
