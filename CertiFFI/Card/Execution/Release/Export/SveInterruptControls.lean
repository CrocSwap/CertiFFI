/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.M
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

theorem interruptControls {c : Translate.Cfg} {acc : AccessDescriptor} {req : InterruptReq}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (before : State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
      Iesb.EntryCtx el before ∧ CatchQuiet before ∧
      AArch64_TakeException el rec s.regs._PC off before =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      before.regs._Z = s.regs._Z ∧ before.events = s.events ∧
      CycleSynchronousEntryConfig before.regs ∧ before.regs.PSTATE.EL = EL0 ∧
      SimdLength.lengthAt before.regs = 128 := by
  obtain ⟨live, nmi, tme, ras⟩ := H.interruptCfg matched
  obtain ⟨entry, el, rec, off, ctx, quiet, run, frame, log⟩ :=
    IsaWitness.ModelIface.Arch.S3Interrupt.takePending_frame H.execReady.1.user
      H.ready.cfg.debugOff live nmi tme ras taken
  refine ⟨entry, el, rec, off, ctx, quiet, run, ?_⟩
  rcases frame with eq | ⟨_, eq⟩ <;> rw [eq] <;>
    exact ⟨rfl, log, H.syncCfg, H.execReady.1.user.el0, matchedLength matched⟩

end CertiFFI.Card.Execution.Std.SveV1
