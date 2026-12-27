/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Register
public import IsaWitness.Release.Export.SveV1.P.Decode
public import IsaWitness.Release.Export.SveV1.P.Draws
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Gate
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.Cycle.Export.SveV1.R
public import IsaWitness.Release.Export.SveV1.P
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Decode
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Std.SveV1 (RegisterExit bodyExit executionFrame registerPath)
open IsaWitness.Std.SveV1.RegisterExit (normal taken undef)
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

variable {real : Type} [SailReal real] {w : BitVec 32} {k : DeltaKey} {s : State}

theorem registerSaved (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ready : Ready k s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {z : State}
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  haveI := stepSupplier
  have path := registerPath (real := real) key hit ready phase enc matched
  rw [ran] at path
  let t : State := {s with regs := Register.SEE.set k.desc.see s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  exact bodySaved (s := t) (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready k.desc.see phase)
    (executionFrame cfg enc matched) path

theorem registerResult (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ready : Ready k s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((__DecodeExecute (real := real) .__A64 w : SailM Unit) s) := by
  haveI := stepSupplier
  let t : State := {s with regs := Register.SEE.set k.desc.see s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  exact bodyExit (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready k.desc.see phase)
    (executionFrame cfg enc matched) (registerPath key hit ready phase enc matched)

theorem registerError (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ready : Ready k s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {ex : exception} {z : State}
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) z)
    (nt : IsExceptionTaken ex ≠ true) : ex = .Error_Undefined () := by
  have result := registerResult (real := real) key hit ready phase enc matched
  rw [ran] at result
  cases result with
  | normal _ eq _ => cases eq
  | taken _ eq _ => cases eq; exact (nt rfl).elim
  | undef _ eq _ => cases eq; rfl

end CertiFFI.Card.Rules.Std.SveV1
