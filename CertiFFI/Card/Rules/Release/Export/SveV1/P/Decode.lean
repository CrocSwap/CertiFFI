/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Execute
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

theorem registerDispatch {real : Type} [SailReal real] {k : DeltaKey}
    (p : Program k) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body k.desc.see [])
    (x : p.Fields) (s : State) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (exit : ∀ b t, ReadyBtiStep.ExecutionConfig t.regs → CycleExecReady t →
      ThisInstrA64 t.regs → MatchesChipFull gb10 t.regs → RegisterExit ((body b x).run t)) :
    (__DecodeExecute (real := real) .__A64 (p.encode x) : SailM Unit) s =
      (__DecodeA64 (real := real) s.regs._PC.toNat (p.encode x) : SailM Unit) s ∧
    RegisterExit ((__DecodeExecute (real := real) .__A64 (p.encode x) : SailM Unit) s) := by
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
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have post := exit b t cfg
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready k.desc.see phase) enc matched
  rw [decodeNoRetry _ s phase, run]
  · exact ⟨rfl, post⟩
  · intro e u err
    rw [run] at err
    cases post with
    | normal _ h _ => rw [h] at err; cases err
    | undef _ h _ => rw [h] at err; cases err; exact .inl rfl
    | taken _ h _ => rw [h] at err; cases err; exact .inr rfl

theorem registerDecode {real : Type} [SailReal real] {k : DeltaKey}
    (p : Program k) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body k.desc.see [])
    (x : p.Fields) (s : State) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (exit : ∀ b t, ReadyBtiStep.ExecutionConfig t.regs → CycleExecReady t →
      ThisInstrA64 t.regs → MatchesChipFull gb10 t.regs → RegisterExit ((body b x).run t)) :
    RegisterExit ((__DecodeExecute (real := real) .__A64 (p.encode x) : SailM Unit) s) := by
  exact (registerDispatch (real := real) p step body casesEq x s ready phase enc matched exit).2

theorem cntbDecodeExit {real : Type} [SailReal real] (x : Cntb.Fields) (s : State)
    (ready : Ready .cntb s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((__DecodeExecute (real := real) .__A64 (Cntb.encode x) : SailM Unit) s) :=
  registerDecode Cntb.program cntbStep IsaWitness.Forms.Impl.Forms.Sve.Cntb.body
    rfl x s ready phase enc matched (cntbExit x)

theorem dupDecodeExit {real : Type} [SailReal real] (x : Dup.Fields) (s : State)
    (ready : Ready .dup s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((__DecodeExecute (real := real) .__A64 (Dup.encode x) : SailM Unit) s) :=
  registerDecode Dup.program dupStep IsaWitness.Forms.Impl.Forms.Sve.Dup.body
    rfl x s ready phase enc matched (dupExit x)

theorem ptrueDecodeExit {real : Type} [SailReal real] (x : Ptrue.Fields) (s : State)
    (ready : Ready .ptrue s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((__DecodeExecute (real := real) .__A64 (Ptrue.encode x) : SailM Unit) s) :=
  registerDecode Ptrue.program ptrueStep IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body
    rfl x s ready phase enc matched (ptrueExit x)

theorem whileloDecodeExit {real : Type} [SailReal real] (x : Whilelo.Fields) (s : State)
    (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((__DecodeExecute (real := real) .__A64 (Whilelo.encode x) : SailM Unit) s) :=
  registerDecode Whilelo.program whileloStep IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body
    rfl x s ready phase enc matched (whileloExit x)

end CertiFFI.Card.Rules.Std.SveV1
