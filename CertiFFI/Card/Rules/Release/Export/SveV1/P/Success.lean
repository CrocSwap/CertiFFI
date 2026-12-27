/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P.Selected
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Success
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.P
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Decode
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Std.SveV1 (RegisterExit cntbExit dupExit ptrueExit registerDispatch whileloExit)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.UserView IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.ModelIface.Step.SveV1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.SimdLength
theorem registerRun {real : Type} [SailReal real] {k : DeltaKey}
    (p : Program k) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body k.desc.see [])
    (x : p.Fields) (s : State) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (exit : ∀ b t, ReadyBtiStep.ExecutionConfig t.regs → CycleExecReady t →
      ThisInstrA64 t.regs → MatchesChipFull gb10 t.regs → RegisterExit ((body b x).run t)) :
    let t := { s with regs := Register.SEE.set k.desc.see s.regs }
    (__DecodeExecute (real := real) .__A64 (p.encode x) : SailM Unit) s =
      (body (featureAt s.regs .FEAT_BTI) x).run t := by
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
  exact (registerDispatch (real := real) p step body casesEq x s ready phase enc matched
    exit).1.trans run

theorem cntbSuccess {real : Type} [SailReal real] (x : Cntb.Fields) (s z : State)
    (ready : Ready .cntb s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 (Cntb.encode x) : SailM Unit) s = .ok () z) :
    let t := { s with regs := Register.SEE.set DeltaKey.cntb.desc.see s.regs }
    ∃ u, GateFrame t u ∧
      (Cntb.finish x.imm4 x.pattern x.rd).run u = .ok () z := by
  let t : State := { s with regs := Register.SEE.set DeltaKey.cntb.desc.see s.regs }
  have run := (registerRun (real := real) Cntb.program cntbStep
    IsaWitness.Forms.Impl.Forms.Sve.Cntb.body
    rfl x s ready phase enc matched (cntbExit x)).symm.trans ok
  exact gateSuccess (Cntb.finish x.imm4 x.pattern x.rd) (featureAt s.regs .FEAT_BTI)
    t z (gb10_sve matched) (gb10_noSME matched) run

theorem dupSuccess {real : Type} [SailReal real] (x : Dup.Fields) (s z : State)
    (ready : Ready .dup s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 (Dup.encode x) : SailM Unit) s = .ok () z) :
    let t := { s with regs := Register.SEE.set DeltaKey.dup.desc.see s.regs }
    let vl := (lengthAt s.regs).toNat
    ∃ u, GateFrame t u ∧
      (IsaWitness.Std.SveV1.Dup.finish (Dup.destination x) vl (Dup.width x) x.rn).run u = .ok () z := by
  let t : State := { s with regs := Register.SEE.set DeltaKey.dup.desc.see s.regs }
  have run := (registerRun (real := real) Dup.program dupStep
    IsaWitness.Forms.Impl.Forms.Sve.Dup.body
    rfl x s ready phase enc matched (dupExit x)).symm.trans ok
  exact lengthSuccess (fun vl => IsaWitness.Std.SveV1.Dup.finish (Dup.destination x) vl
    (Dup.width x) x.rn)
    (featureAt s.regs .FEAT_BTI) t z (gb10_sve matched) (gb10_noSME matched) run

theorem ptrueSuccess {real : Type} [SailReal real] (x : Ptrue.Fields) (s z : State)
    (ready : Ready .ptrue s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 (Ptrue.encode x) : SailM Unit) s = .ok () z) :
    let t := { s with regs := Register.SEE.set DeltaKey.ptrue.desc.see s.regs }
    let vl := (lengthAt s.regs).toNat
    ∃ u, GateFrame t u ∧
      (IsaWitness.Std.SveV1.Ptrue.finish (Ptrue.destination x) vl (Ptrue.width x) x.pattern).run u = .ok () z := by
  let t : State := { s with regs := Register.SEE.set DeltaKey.ptrue.desc.see s.regs }
  have run := (registerRun (real := real) Ptrue.program ptrueStep
    IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body
    rfl x s ready phase enc matched (ptrueExit x)).symm.trans ok
  exact lengthSuccess (fun vl => IsaWitness.Std.SveV1.Ptrue.finish (Ptrue.destination x) vl
    (Ptrue.width x) x.pattern)
    (featureAt s.regs .FEAT_BTI) t z (gb10_sve matched) (gb10_noSME matched) run

theorem whileloSuccess {real : Type} [SailReal real] (x : Whilelo.Fields) (s z : State)
    (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 (Whilelo.encode x) : SailM Unit) s = .ok () z) :
    let t := { s with regs := Register.SEE.set DeltaKey.whilelo.desc.see s.regs }
    let vl := (lengthAt s.regs).toNat
    ∃ u, GateFrame t u ∧
      (IsaWitness.Std.SveV1.Whilelo.finish (Whilelo.destination x) vl
        (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm).run u = .ok () z := by
  let t : State := { s with regs := Register.SEE.set DeltaKey.whilelo.desc.see s.regs }
  have run := (registerRun (real := real) Whilelo.program whileloStep
    IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body
    rfl x s ready phase enc matched (whileloExit x)).symm.trans ok
  exact lengthSuccess (fun vl => IsaWitness.Std.SveV1.Whilelo.finish (Whilelo.destination x) vl
    (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm)
    (featureAt s.regs .FEAT_BTI) t z (gb10_sve matched) (gb10_noSME matched) run

end CertiFFI.Card.Rules.Std.SveV1
