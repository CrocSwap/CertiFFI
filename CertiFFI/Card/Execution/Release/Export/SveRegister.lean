/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Decode
public import CertiFFI.Card.Execution.Release.Export.SveAccess
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Step.Export.S3Undef

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.UserView IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.ModelFacts.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Step.SveV1
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private abbrev guards : List CallKind := [.branchTargetException, .fpAccessTrap, .takeException]

private theorem guardFails {α : Type} (c : Call α) (h : c.kind ∈ guards) (s : State) :
    ∃ e t, c.run s = .error e t := by
  cases c with
  | mem m => cases m <;> simp [Call.kind, Mem.Call.kind, guards] at h
  | sys op => cases op <;> simp [Call.kind, guards] at h
  | userSys op => cases op <;> simp [Call.kind, guards] at h
  | exc e =>
    cases e with
    | branchTargetException va => exact (AlwaysErr.Facts.ae_bte va).err s
    | takeException el r pc off => exact ae_take_u el r pc off s
    | fpAccessTrap el => exact ae_fpTrap_u el s
    | _ => simp [Call.kind, Exc.kind, guards] at h
  | _ => simp [Call.kind, guards] at h

private theorem registerLog {p : Prog} (calls : p.Calls guards) :
    p.DrawsSafe → ∀ {s z : State}, p.run s = .ok () z → z.events = s.events := by
  induction calls with
  | done => intro _ s z h; cases h; rfl
  | setRegs _ ih =>
    intro safe s z h
    rw [Run.Facts.Part1.run_setRegs] at h
    have eq := ih safe h
    exact eq
  | bump _ ih =>
    intro safe s z h
    rw [Run.Facts.Part1.run_bump] at h
    have eq := ih safe h
    exact eq
  | skip _ ih =>
    intro safe s z h
    rw [Run.Facts.Part1.run_skip] at h
    exact (ih safe h).trans (GateFrame.bumps _ s).2.2.2
  | peek _ ih => intro safe s z h; rw [Run.Facts.Part1.run_peek] at h; exact ih _ (safe _) h
  | @choose α site u k _ ih =>
    intro safe s z h
    simp only [Prog.DrawsSafe] at safe
    obtain ⟨v, eq⟩ := IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts.undef_pure u safe.1
      (nextLabel site s) (bumpState site s)
    rw [Run.Facts.Part1.run_choose, eq] at h
    exact ih v (safe.2 v) (s := bumpState site s) h
  | test _ _ yes no =>
    intro safe s z h
    simp only [Prog.DrawsSafe] at safe
    rw [Run.Facts.Part1.run_test] at h
    split at h
    · exact yes safe.1 h
    · exact no safe.2 h
  | @call α c k allowed _ _ =>
    intro _ s z h
    obtain ⟨_, _, eq⟩ := guardFails (c s) (allowed s) s
    rw [Run.Facts.Part1.run_call, eq] at h
    cases h
  | raise => intro _ s z h; cases h


open Leak IsaWitness.Std.Leak

private theorem registerEvents {real : Type} [SailReal real] {k : DeltaKey}
    (p : Program k) (facts : ProgramFacts p) (only : p.calls = guards)
    (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body k.desc.see [])
    (exit : ∀ x b t, ReadyBtiStep.ExecutionConfig t.regs → CycleExecReady t →
      ThisInstrA64 t.regs → MatchesChipFull gb10 t.regs → RegisterExit ((body b x).run t))
    {w : BitVec 32} {s z : State} (hit : w &&& k.desc.mask = k.desc.value)
    (ready : Ready k s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.events = s.events ∧ dataVATraceV3 (eventDelta s z) = [] := by
  haveI := stepSupplier
  obtain ⟨x, rfl⟩ := facts.onto w hit
  obtain ⟨c, mem, ctx⟩ := facts.covers s ready
  have eq := registerDispatch (real := real) p facts.step body casesEq x s ready phase enc
    matched (exit x)
  rw [eq.1, facts.step c mem real x _ s ready ctx] at ran
  have calls := facts.calls c mem real x
  rw [only] at calls
  have same := registerLog calls (facts.draws c mem real x) ran
  exact ⟨same, (IsaWitness.ModelIface.Step.Leak.L3A.noDataV3_of_events_eq same).2.2⟩

theorem whileloEvents {real : Type} [SailReal real] {s z : State} {w : BitVec 32}
    (hit : w &&& DeltaKey.whilelo.desc.mask = DeltaKey.whilelo.desc.value)
    (ready : Ready .whilelo s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.events = s.events ∧ dataVATraceV3 (eventDelta s z) = [] :=
  registerEvents Whilelo.program whileloFacts rfl IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body
    rfl whileloExit hit ready phase enc matched ran

theorem cntbEvents {real : Type} [SailReal real] {s z : State} {w : BitVec 32}
    (hit : w &&& DeltaKey.cntb.desc.mask = DeltaKey.cntb.desc.value)
    (ready : Ready .cntb s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.events = s.events ∧ dataVATraceV3 (eventDelta s z) = [] :=
  registerEvents Cntb.program cntbFacts rfl IsaWitness.Forms.Impl.Forms.Sve.Cntb.body
    rfl cntbExit hit ready phase enc matched ran

theorem dupEvents {real : Type} [SailReal real] {s z : State} {w : BitVec 32}
    (hit : w &&& DeltaKey.dup.desc.mask = DeltaKey.dup.desc.value)
    (ready : Ready .dup s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.events = s.events ∧ dataVATraceV3 (eventDelta s z) = [] :=
  registerEvents Dup.program dupFacts rfl IsaWitness.Forms.Impl.Forms.Sve.Dup.body
    rfl dupExit hit ready phase enc matched ran

theorem ptrueEvents {real : Type} [SailReal real] {s z : State} {w : BitVec 32}
    (hit : w &&& DeltaKey.ptrue.desc.mask = DeltaKey.ptrue.desc.value)
    (ready : Ready .ptrue s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.events = s.events ∧ dataVATraceV3 (eventDelta s z) = [] :=
  registerEvents Ptrue.program ptrueFacts rfl IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body
    rfl ptrueExit hit ready phase enc matched ran

end CertiFFI.Card.Execution.Std.SveV1
