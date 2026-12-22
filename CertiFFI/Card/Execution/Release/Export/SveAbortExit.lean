/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3DataAbort
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Export.SveV1.L
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.UserSveMatched
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Outcome
import IsaWitness.Release.Export.SveV1.Step

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 16000

theorem abortExit {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    (phase : CycleExecReady s) (frame : ExecFrame s.regs)
    (kind : acc.acctype = .AccessType_SVE) (trace : SveAbortTrace va acc s.regs t) :
    CycleEpilogueReady t ∧ BttNotReset t.regs ∧ t.regs.PSTATE.EL ≠ EL0 := by
  obtain ⟨fault, before, _, _, _, _, same, shape, access, abort, _⟩ := trace
  have not16 : s.regs.__ThisInstrEnc ≠ .__T16 := by rw [frame.2]; intro h; cases h
  obtain ⟨el, rec, entry, z, levels, _, regs, _, _, _, _, _, take, run, target, _,
      _, _, idle, route⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log s before va fault phase
      frame.1.1 frame.1.2.1 frame.1.2.2 not16 same shape (by rw [access, kind]; rfl)
  rw [abort] at run
  cases run
  have kept := (Decode.takeException_user_eq _ _ _ _ _ _ _
    (by rw [regs]; exact phase.1.btt) (by rw [regs]; exact phase.1.user.aarch64) take).2
  refine ⟨⟨idle, route⟩, kept, ?_⟩
  rw [target]
  rcases levels with rfl | rfl <;> decide

end CertiFFI.Card.Execution.Std.SveV1
