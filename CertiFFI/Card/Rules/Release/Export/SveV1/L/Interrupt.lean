/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveInterruptControls
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
public import IsaWitness.Release.Export.SveV1.L.Entry
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCuts
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception Leak IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem loadInterrupt {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {req : InterruptReq} (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (poll : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    Quiet dataVATraceV3 s t ∧ t.regs.PSTATE.EL ≠ EL0 ∧ LoadFacts.entryZ s t := by
  obtain ⟨a, el, rec, off, ctx, quiet, run, bank, _, cfg, level, length⟩ :=
    interruptControls H matched poll
  obtain ⟨⟨δ, log⟩, _, nil⟩ := pollEvents H matched poll
  have receipt := (_root_.IsaWitness.Std.Exception.Iesb.takeException_observed
    el rec s.regs._PC off a ctx quiet).2 _ _ run
  obtain ⟨_, _, _, _, _, ps, _⟩ := receipt.2
  have target : t.regs.PSTATE.EL = el := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  exact ⟨⟨δ, log, by rw [← eventDelta_of_append log]; exact nil⟩,
    fun eq => ctx.el_ne0 (target.symm.trans eq),
    loadTakenZ ctx quiet cfg level length bank run rfl⟩

end CertiFFI.Card.Rules.Std.SveV1
