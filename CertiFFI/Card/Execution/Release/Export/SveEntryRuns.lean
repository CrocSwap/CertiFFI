/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.S3InterruptMain
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.S3Fetch
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Body
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Mid
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
public import IsaWitness.Release.Export.UserSpAlignProjection
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Outcome
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.UserSveMatched
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
attribute [local instance] stepSupplier
set_option autoImplicit false

open IsaWitness.Chip IsaWitness.Chip.GB10
variable {s t : State}

theorem interruptRun {c : Translate.Cfg} {acc : AccessDescriptor} {req : InterruptReq}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (before : State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
      Iesb.EntryCtx el before ∧ CatchQuiet before ∧
      AArch64_TakeException el rec s.regs._PC off before =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      before.regs._Z = s.regs._Z ∧ before.events = s.events := by
  obtain ⟨live, nmi, tme, ras⟩ := H.interruptCfg matched
  exact IsaWitness.ModelIface.Arch.S3Interrupt.takePending_cut H.execReady.1.user
    H.ready.cfg.debugOff live nmi tme ras taken

theorem undefinedRun (phase : CycleExecReady s) (cfg : CycleSynchronousEntryConfig s.regs)
    {enc : __InstrEnc} {word : BitVec 32}
    (taken : execHandler enc word (.Error_Undefined ()) s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (before : State) (el : BitVec 2) (rec : ExceptionRecord),
      Drive.Same s before ∧ Iesb.EntryCtx el before ∧ CatchQuiet before ∧
      AArch64_TakeException el rec s.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) t := by
  have a64 : UsingAArch32 () s = .ok false s :=
    IsaWitness.Std.Exception.usingAArch32_false s phase.1.user.aarch64
      (by simp [phase.1.user.aa64el0])
  have trapped : ((IsSEE (.Error_Undefined ()) || IsUNDEFINED (.Error_Undefined ())) ||
      IsUNPREDICTABLE (.Error_Undefined ())) = true := rfl
  simp only [execHandler, trapped, ite_true, bind, EStateM.bind, a64,
    Bool.false_eq_true, ite_false] at taken
  obtain ⟨el, rec, before, _, _, _, same, ctx, quiet, run, fault, _⟩ :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.undef_take s phase cfg.1 cfg.2.1
  rw [fault] at taken
  cases taken
  exact ⟨before, el, rec, same, ctx, quiet, run⟩

theorem btiRun (phase : CycleExecReady s) (frame : ExecFrame s.regs)
    (noIT : Register.ShouldAdvanceIT.get s.regs = false)
    (taken : AArch64_BranchTargetException (pcBits s) s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (before : State) (el : BitVec 2) (rec : ExceptionRecord),
      Drive.Same s before ∧ Iesb.EntryCtx el before ∧ CatchQuiet before ∧
      AArch64_TakeException el rec s.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨el, rec, before, _, _, _, same, ctx, quiet, run, fault, _⟩ :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.bti_take s phase frame.1.1 frame.1.2.1 frame.2 noIT
  rw [fault] at taken
  cases taken
  exact ⟨before, el, rec, same, ctx, quiet, run⟩

theorem spFaultRun {s : State} (phase : CycleExecReady s) (frame : ExecFrame s.regs)
    (taken : AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (before : State) (el : BitVec 2) (rec : ExceptionRecord),
      Drive.Same s before ∧ Iesb.EntryCtx el before ∧ CatchQuiet before ∧
      AArch64_TakeException el rec s.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) t := by
  have user := phase.1.user
  let el := if el2At s.regs && hcrTge s.regs then EL2 else EL1
  have he : el = EL1 ∨ el = EL2 ∨ el = EL3 := by
    unfold el; split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  have on2 : el = EL2 → (el2Enabled s).1 = true := by
    rw [IsaWitness.Std.SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0]
    unfold el
    split
    · rename_i hOn; exact fun _ => (Bool.and_eq_true_iff.mp hOn).1
    · intro h; cases h
  obtain ⟨rec, entry, _, same, ctx, quiet, take, run, ht, hr, spe, ss⟩ :=
    IsaWitness.ModelIface.Step.S3Undef.routed_take_pf s phase frame.1.1 frame.1.2.1 frame.2 el he
      on2 (by simp [EntryReportKind])
      (IsaWitness.ModelIface.Step.S3CallSub.spAlign_handoff s user.el0 user.noAArch32Above
        user.aa64el0)
  rw [run] at taken
  cases taken
  exact ⟨entry, el, rec, same, ctx, quiet, take⟩

end CertiFFI.Card.Execution.Std.SveV1
