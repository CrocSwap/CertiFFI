/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P.Selected
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Success
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.P
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Decode
import IsaWitness.ModelIface.Step.Export.S3Undef

public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Success
public import IsaWitness.Release.Export.SveAccess
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.GateError
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (cntbExit dupExit gateErrorFrame lengthGateErrorFrame ptrueExit whileloExit)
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
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

theorem cntbGateError {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} {exc : exception} (sel : select w floor = some (.extra .cntb))
    (ready : Ready .cntb s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User exc) z) :
    z.mem = s.mem ∧ (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) ∧
      let t := {s with regs := Register.SEE.set DeltaKey.cntb.desc.see s.regs}
      let b := featureAt t.regs .FEAT_BTI
      (IsaWitness.Std.SveV1.gate b (EodCases.eodW b (checkSVE .done))).run t =
        .error (.User exc) z := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Cntb.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ran
  let t : State := { s with regs := Register.SEE.set DeltaKey.cntb.desc.see s.regs }
  have run := (registerRun (real := real) Cntb.program cntbStep
    IsaWitness.Forms.Impl.Forms.Sve.Cntb.body
    rfl x s ready phase enc matched (cntbExit x)).symm.trans ran
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have phaseT := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready DeltaKey.cntb.desc.see phase
  let b := featureAt s.regs .FEAT_BTI
  let body := (Cntb.finish x.imm4 x.pattern x.rd)
  have frame := gateErrorFrame (s := t) b body (cntbReturns _ _ _)
    phaseT matched run
  exact ⟨frame.2.1, frame.2.2, gateDrop body b t z exc cfg (gb10_sve matched)
    (cntbReturns _ _ _) run⟩

theorem dupGateError {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} {exc : exception} (sel : select w floor = some (.extra .dup))
    (ready : Ready .dup s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User exc) z) :
    z.mem = s.mem ∧ (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) ∧
      let t := {s with regs := Register.SEE.set DeltaKey.dup.desc.see s.regs}
      let b := featureAt t.regs .FEAT_BTI
      (IsaWitness.Std.SveV1.withVL fun _ => IsaWitness.Std.SveV1.gate b (EodCases.eodW b (checkSVE .done))).run t =
        .error (.User exc) z := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Dup.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ran
  let t : State := { s with regs := Register.SEE.set DeltaKey.dup.desc.see s.regs }
  have run := (registerRun (real := real) Dup.program dupStep
    IsaWitness.Forms.Impl.Forms.Sve.Dup.body
    rfl x s ready phase enc matched (dupExit x)).symm.trans ran
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have phaseT := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready DeltaKey.dup.desc.see phase
  let b := featureAt s.regs .FEAT_BTI
  let body := (fun vl => IsaWitness.Std.SveV1.Dup.finish (Dup.destination x) vl
    (Dup.width x) x.rn)
  have frame := lengthGateErrorFrame (s := t) b body (fun _ => dupReturns _ _ _ _)
    phaseT matched run
  exact ⟨frame.2.1, frame.2.2, lengthDrop body b t z exc cfg (gb10_sve matched)
    (fun _ => dupReturns _ _ _ _) run⟩

theorem ptrueGateError {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} {exc : exception} (sel : select w floor = some (.extra .ptrue))
    (ready : Ready .ptrue s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User exc) z) :
    z.mem = s.mem ∧ (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) ∧
      let t := {s with regs := Register.SEE.set DeltaKey.ptrue.desc.see s.regs}
      let b := featureAt t.regs .FEAT_BTI
      (IsaWitness.Std.SveV1.withVL fun _ => IsaWitness.Std.SveV1.gate b (EodCases.eodW b (checkSVE .done))).run t =
        .error (.User exc) z := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Ptrue.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ran
  let t : State := { s with regs := Register.SEE.set DeltaKey.ptrue.desc.see s.regs }
  have run := (registerRun (real := real) Ptrue.program ptrueStep
    IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body
    rfl x s ready phase enc matched (ptrueExit x)).symm.trans ran
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have phaseT := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready DeltaKey.ptrue.desc.see phase
  let b := featureAt s.regs .FEAT_BTI
  let body := (fun vl => IsaWitness.Std.SveV1.Ptrue.finish (Ptrue.destination x) vl
    (Ptrue.width x) x.pattern)
  have frame := lengthGateErrorFrame (s := t) b body (fun _ => ptrueReturns _ _ _ _)
    phaseT matched run
  exact ⟨frame.2.1, frame.2.2, lengthDrop body b t z exc cfg (gb10_sve matched)
    (fun _ => ptrueReturns _ _ _ _) run⟩

theorem whileloGateError {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} {exc : exception} (sel : select w floor = some (.extra .whilelo))
    (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User exc) z) :
    z.mem = s.mem ∧ (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) ∧
      let t := {s with regs := Register.SEE.set DeltaKey.whilelo.desc.see s.regs}
      let b := featureAt t.regs .FEAT_BTI
      (IsaWitness.Std.SveV1.withVL fun _ => IsaWitness.Std.SveV1.gate b (EodCases.eodW b (checkSVE .done))).run t =
        .error (.User exc) z := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Whilelo.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ran
  let t : State := { s with regs := Register.SEE.set DeltaKey.whilelo.desc.see s.regs }
  have run := (registerRun (real := real) Whilelo.program whileloStep
    IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body
    rfl x s ready phase enc matched (whileloExit x)).symm.trans ran
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have phaseT := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready DeltaKey.whilelo.desc.see phase
  let b := featureAt s.regs .FEAT_BTI
  let body := (fun vl => IsaWitness.Std.SveV1.Whilelo.finish (Whilelo.destination x) vl
    (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm)
  have frame := lengthGateErrorFrame (s := t) b body (fun _ => whileloReturns _ _ _ _ _ _)
    phaseT matched run
  exact ⟨frame.2.1, frame.2.2, lengthDrop body b t z exc cfg (gb10_sve matched)
    (fun _ => whileloReturns _ _ _ _ _ _) run⟩

end CertiFFI.Card.Rules.Std.SveV1
