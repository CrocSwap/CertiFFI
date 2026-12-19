/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
public import IsaWitness.ModelIface.Step.Export.UserCoreFpSupport
public import IsaWitness.ModelIface.Decode.Export.UserFpSignal
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Decode.FormsStep.FpException
namespace CertiFFI.Card.Execution.Release.Export.CoreFpSupport
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- GB10 has no SME. Each enabled cause reaches the FP exception handler in the pinned model. -/
theorem enabledTrap (i : Fin 20) (s : State) (chip : CoreMatches (core i) s.regs)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (except : FPExc) (fpcr : BitVec 64)
    (bit : fpcr.getLsbD (cumulativeBit except + 8) = true) :
    let t := bumpState 890 s
    let u := bumpState 6 t
    let v := bumpState 8 u
    ∃ bits : BitVec 8, (Undef.bits 8).run (nextLabel 6 t) u = .ok bits u ∧
      ∃ (el : BitVec 2) (recd : ExceptionRecord) (a : State), ∃ e z,
        (el = EL1 ∨ el = EL2) ∧ recd.exceptype = Exception.Exception_FPTrappedException ∧
        (∀ ase, FPProcessException except fpcr s =
          AArch64_FPTrappedException ase (BitVec.update bits (cumulativeBit except) (Bit 1#1)) v) ∧
        FPProcessException except fpcr s = AArch64_TakeException el recd a.regs._PC 0 a ∧
        FPProcessException except fpcr s = .error e z := by
  intro t u v
  have off : featureAt s.regs .FEAT_SME = false := by
    apply chip.2.2
    unfold core
    split <;> rfl
  obtain ⟨bits, read, signal⟩ :=
    IsaWitness.ModelIface.Decode.CoreFpSupport.enabled s cfg off except fpcr bit
  let raised := BitVec.update bits (cumulativeBit except) (Bit 1#1)
  obtain ⟨el, recd, a, e, z, levels, kind, take, err⟩ :=
    IsaWitness.ModelIface.Decode.CoreFpSupport.trapResult v raised
  have path := ((signal false).trans (trapProgram_run false raised v cfg)).trans take
  exact ⟨bits, read, el, recd, a, e, z, levels, kind, signal, path, path.trans err⟩

/-- The enable bit can survive FPCR read without changing any core matching condition. -/
theorem invalidOp (i : Fin 20) (s : State) (chip : CoreMatches (core i) s.regs)
    (imp : CoreMatchesImpdef (core i) s.regs) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    let x := {s with regs := {s.regs with FPCR := 256#64}}
    CoreMatches (core i) x.regs ∧ CoreMatchesImpdef (core i) x.regs ∧
    ReadyBtiStep.ExecutionConfig x.regs ∧ FPCR_read () x = .ok 256#64 x ∧
    ∃ (el : BitVec 2) (recd : ExceptionRecord) (a : State), ∃ e z,
      (el = EL1 ∨ el = EL2) ∧ recd.exceptype = Exception.Exception_FPTrappedException ∧
      FPProcessException .FPExc_InvalidOp 256#64 x = AArch64_TakeException el recd a.regs._PC 0 a ∧
      FPProcessException .FPExc_InvalidOp 256#64 x = .error e z := by
  intro x
  have live : ReadyBtiStep.ExecutionConfig x.regs :=
    ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
  obtain ⟨_, _, el, recd, a, e, z, levels, kind, _, run, err⟩ :=
    enabledTrap i x chip live .FPExc_InvalidOp 256#64 (by decide)
  exact ⟨chip, imp, live, IsaWitness.ModelIface.Decode.CoreFpSupport.readEnabled s,
    el, recd, a, e, z, levels, kind, run, err⟩

end CertiFFI.Card.Execution.Release.Export.CoreFpSupport
