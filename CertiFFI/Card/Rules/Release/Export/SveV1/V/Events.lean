/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Log
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Step.Export.S3DataAbort
public import IsaWitness.Release.Export.SveV1.P.Draws
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Gate
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.Cycle.Export.SveV1.R
public import IsaWitness.Release.Export.SveV1.P
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Decode
import IsaWitness.ModelIface.Step.Export.S3Undef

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

open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception

theorem cntbEvent (x : Cntb.Fields) (b : Bool) (s : State)
    (matched : MatchesChipFull gb10 s.regs) :
    EventPath s ((Cntb.body b x).run s) := by
  haveI := stepSupplier
  exact eventGate s s ⟨rfl, rfl, rfl, rfl⟩ (Cntb.finish x.imm4 x.pattern x.rd) b
    (gb10_sve matched) (gb10_noSME matched) (cntbReturns _ _ _)

theorem dupEvent (x : Dup.Fields) (b : Bool) (s : State)
    (matched : MatchesChipFull gb10 s.regs) :
    EventPath s ((IsaWitness.Forms.Impl.Forms.Sve.Dup.body b x).run s) := by
  haveI := stepSupplier
  exact eventLength (fun vl => IsaWitness.Std.SveV1.Dup.finish (Dup.destination x) vl
    (Dup.width x) x.rn) b s (gb10_sve matched)
    (gb10_noSME matched) (fun _ => dupReturns _ _ _ _)

theorem ptrueEvent (x : Ptrue.Fields) (b : Bool) (s : State)
    (matched : MatchesChipFull gb10 s.regs) :
    EventPath s ((IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body b x).run s) := by
  haveI := stepSupplier
  exact eventLength (fun vl => IsaWitness.Std.SveV1.Ptrue.finish (Ptrue.destination x) vl
    (Ptrue.width x) x.pattern) b s (gb10_sve matched)
    (gb10_noSME matched) (fun _ => ptrueReturns _ _ _ _)

theorem whileloEvent (x : Whilelo.Fields) (b : Bool) (s : State)
    (matched : MatchesChipFull gb10 s.regs) :
    EventPath s ((IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body b x).run s) := by
  haveI := stepSupplier
  exact eventLength (fun vl => IsaWitness.Std.SveV1.Whilelo.finish (Whilelo.destination x) vl
    (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm) b s (gb10_sve matched)
    (gb10_noSME matched) (fun _ => whileloReturns _ _ _ _ _ _)

private theorem fieldsLog {real : Type} [SailReal real] {k : DeltaKey}
    (p : Program k) (facts : ProgramFacts p)
    (kinds : p.calls = [.branchTargetException, .fpAccessTrap, .takeException])
    (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body k.desc.see [])
    (x : p.Fields) (s : State) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (path : ∀ b t, CycleExecReady t → MatchesChipFull gb10 t.regs →
      BodyPath t ((body b x).run t))
    (log : ∀ b t, MatchesChipFull gb10 t.regs → EventPath t ((body b x).run t)) :
    let z := resultState ((__DecodeExecute (real := real) .__A64 (p.encode x) : SailM Unit) s)
    z.events = s.events ∧ z.mem = s.mem ∧ z.tags = s.tags := by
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
      (body b x).run t := facts.step c mem real x _ s ready ctx
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have phaseT := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready k.desc.see phase
  have branch := path b t phaseT matched
  have post := bodyExit phaseT (executionFrame cfg enc matched) branch
  have full : (__DecodeExecute (real := real) .__A64 (p.encode x) : SailM Unit) s =
      (body b x).run t := by
    rw [decodeNoRetry _ s phase, run]
    intro e u err
    rw [run] at err
    cases post with
    | normal _ h _ => rw [h] at err; cases err
    | undef _ h _ => rw [h] at err; cases err; exact .inl rfl
    | taken _ h _ => rw [h] at err; cases err; exact .inr rfl
  have calls := facts.calls c mem real x
  rw [kinds] at calls
  have track := log b t matched
  have off := (executionFrame cfg enc matched).1.2.1
  dsimp only
  rw [full]
  cases post with
  | normal z ok _ =>
    rw [ok]
    exact regOkQuiet calls (facts.draws c mem real x) (s := s) (t := z) ok
  | undef z err _ | taken z err _ =>
    rw [err] at track ⊢
    have preserved := errorLog (s := t) (z := z) phaseT off track
    exact preserved

variable {real : Type} [SailReal real] {w : BitVec 32} {k : DeltaKey} {s : State}

theorem registerFrameLog (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ready : Ready k s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) s)
    z.events = s.events ∧ z.mem = s.mem ∧ z.tags = s.tags := by
  cases k <;> first | contradiction | skip
  case cntb =>
    obtain ⟨x, rfl⟩ := cntbFacts.onto w hit
    exact fieldsLog Cntb.program cntbFacts rfl
      IsaWitness.Forms.Impl.Forms.Sve.Cntb.body
      rfl x s ready phase enc matched (cntbPath x) (cntbEvent x)
  case dup =>
    obtain ⟨x, rfl⟩ := dupFacts.onto w hit
    exact fieldsLog Dup.program dupFacts rfl
      IsaWitness.Forms.Impl.Forms.Sve.Dup.body
      rfl x s ready phase enc matched (dupPath x) (dupEvent x)
  case ptrue =>
    obtain ⟨x, rfl⟩ := ptrueFacts.onto w hit
    exact fieldsLog Ptrue.program ptrueFacts rfl
      IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body
      rfl x s ready phase enc matched (ptruePath x) (ptrueEvent x)
  case whilelo =>
    obtain ⟨x, rfl⟩ := whileloFacts.onto w hit
    exact fieldsLog Whilelo.program whileloFacts rfl
      IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body
      rfl x s ready phase enc matched (whileloPath x) (whileloEvent x)
end CertiFFI.Card.Rules.Std.SveV1
