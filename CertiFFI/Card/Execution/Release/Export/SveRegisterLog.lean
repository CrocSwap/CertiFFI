/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Execution.Release.Export.SveControls
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Step.Export.S3DataAbort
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
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

variable {s z : State} {w : BitVec 32} {real : Type} [SailReal real]

attribute [local instance] stepSupplier
variable {exc : exception}

private theorem registerError {k : DeltaKey}
    (p : Program k) (facts : ProgramFacts p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body k.desc.see [])
    (exit : ∀ x b t, ReadyBtiStep.ExecutionConfig t.regs → CycleExecReady t →
      ThisInstrA64 t.regs → MatchesChipFull gb10 t.regs → RegisterExit ((body b x).run t))
    (failure : ∀ {u : State} x b, CycleExecReady u → MatchesChipFull gb10 u.regs →
      (body b x).run u = .error (.User exc) z → z.events = u.events)
    (hit : w &&& k.desc.mask = k.desc.value) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User exc) z) :
    z.events = s.events := by
  obtain ⟨x, rfl⟩ := facts.onto w hit
  have eq := registerDispatch (real := real) p facts.step body casesEq x s ready phase enc
    matched (exit x)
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
  rw [eq.1, facts.step c mem real x _ s ready ctx] at ran
  have readyT := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready k.desc.see phase
  have h := failure x b readyT matched ran
  exact h

theorem registerErrorEvents {k : DeltaKey} (reg : RegisterKey k)
    (hit : w &&& k.desc.mask = k.desc.value) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User exc) z) :
    z.events = s.events := by
  cases k <;> try contradiction
  case cntb =>
    refine registerError Cntb.program cntbFacts IsaWitness.Forms.Impl.Forms.Sve.Cntb.body
      rfl cntbExit ?_ hit ready phase enc matched ran
    intro u x b live mt bad
    exact gateErrorLog b (Cntb.finish x.imm4 x.pattern x.rd) (cntbReturns _ _ _) live mt bad
  case dup =>
    refine registerError Dup.program dupFacts IsaWitness.Forms.Impl.Forms.Sve.Dup.body
      rfl dupExit ?_ hit ready phase enc matched ran
    intro u x b live mt bad
    exact lengthGateErrorLog b (fun vl => IsaWitness.Std.SveV1.Dup.finish
      (Dup.destination x) vl (Dup.width x) x.rn)
      (fun _ => dupReturns _ _ _ _) live mt bad
  case ptrue =>
    refine registerError Ptrue.program ptrueFacts IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body
      rfl ptrueExit ?_ hit ready phase enc matched ran
    intro u x b live mt bad
    exact lengthGateErrorLog b (fun vl => IsaWitness.Std.SveV1.Ptrue.finish
      (Ptrue.destination x) vl (Ptrue.width x) x.pattern)
      (fun _ => ptrueReturns _ _ _ _) live mt bad
  case whilelo =>
    refine registerError Whilelo.program whileloFacts IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body
      rfl whileloExit ?_ hit ready phase enc matched ran
    intro u x b live mt bad
    exact lengthGateErrorLog b (fun vl => IsaWitness.Std.SveV1.Whilelo.finish
      (Whilelo.destination x) vl (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm)
      (fun _ => whileloReturns _ _ _ _ _ _) live mt bad

theorem registerStateEvents {k : DeltaKey} (reg : RegisterKey k)
    (hit : w &&& k.desc.mask = k.desc.value) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) (real : Type)
    [SailReal real] :
    (resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) s)).events =
      s.events := by
  have exit : RegisterExit ((__DecodeExecute (real := real) .__A64 w : SailM Unit) s) := by
    cases k <;> try contradiction
    case cntb =>
      obtain ⟨x, rfl⟩ := cntbFacts.onto w hit
      exact cntbDecodeExit x s ready phase enc matched
    case dup =>
      obtain ⟨x, rfl⟩ := dupFacts.onto w hit
      exact dupDecodeExit x s ready phase enc matched
    case ptrue =>
      obtain ⟨x, rfl⟩ := ptrueFacts.onto w hit
      exact ptrueDecodeExit x s ready phase enc matched
    case whilelo =>
      obtain ⟨x, rfl⟩ := whileloFacts.onto w hit
      exact whileloDecodeExit x s ready phase enc matched
  cases exit with
  | normal u ok _ =>
    rw [ok]
    cases k <;> try contradiction
    case cntb => exact (cntbEvents hit ready phase enc matched ok).1
    case dup => exact (dupEvents hit ready phase enc matched ok).1
    case ptrue => exact (ptrueEvents hit ready phase enc matched ok).1
    case whilelo => exact (whileloEvents hit ready phase enc matched ok).1
  | undef u err _ | taken u err _ =>
    rw [err]
    exact registerErrorEvents reg hit ready phase enc matched err

end CertiFFI.Card.Execution.Std.SveV1
