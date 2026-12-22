/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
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

theorem spFaultExit {s : State} (phase : CycleExecReady s) (frame : ExecFrame s.regs) :
    ∃ t, AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ BttNotReset t.regs ∧ t.regs.PSTATE.EL ≠ EL0 := by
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
  obtain ⟨rec, entry, t, same, ctx, quiet, take, run, ht, hr, spe, ss⟩ :=
    IsaWitness.ModelIface.Step.S3Undef.routed_take_pf s phase frame.1.1 frame.1.2.1 frame.2 el he
      on2 (by simp [EntryReportKind])
      (IsaWitness.ModelIface.Step.S3CallSub.spAlign_handoff s user.el0 user.noAArch32Above
        user.aa64el0)
  have kept := (Decode.takeException_user_eq _ _ _ _ _ _ _
    (by rw [same.1]; exact phase.1.btt) (by rw [same.1]; exact user.aarch64) take).2
  refine ⟨t, run, ⟨spe, ss⟩, kept, ?_⟩
  rw [ht]
  rcases he with h | h | h <;> rw [h] <;> decide

end CertiFFI.Card.Execution.Std.SveV1
