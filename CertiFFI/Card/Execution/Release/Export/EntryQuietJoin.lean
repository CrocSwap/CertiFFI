/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.Internal.SvcCallEntry
public import IsaWitness.Release.Export.UserEntryMemQuiet
public import CertiFFI.Card.Execution.Release.Export.RetryTail
public import IsaWitness.ModelIface.Step.Export.HalfA4

/-! # User L2 (A24) Memory and V3 trace frames for actual undefined and SVC entry. -/

@[expose] public noncomputable section
open IsaWitness.Release.Export.UserEntry
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model IsaWitness.ModelIface.Step.Leak.L3A
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Entry
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]

theorem entryQuietJoin {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    {s entry t : State} (same : Drive.Same s entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry)
    {e : exception} (run : AArch64_TakeException el rec ret off entry = .error (.User e) t) :
    QuietDelta s t ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  have eq := takeException_events el rec ret off entry t ctx quiet e run
  exact ⟨noDataV3_of_events_eq (eq.trans same.2.2.2), entryMemQuiet same ctx quiet run⟩

theorem undefinedEntryV3 [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
    {s t : State} (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    {e : exception} (run : AArch64_UndefinedFault () s = .error (.User e) t) :
    QuietDelta s t ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  obtain ⟨el, rec, entry, u, _, _, same, ctx, quiet, taken, eq, _⟩ :=
    hU.undef_take s ready frame.1.1 frame.1.2.1
  rw [eq] at run
  cases run
  exact entryQuietJoin same ctx quiet taken

theorem callSupervisorQuiet [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {s t : State} (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    {imm : BitVec 16} {e : exception}
    (run : AArch64_CallSupervisor imm s = .error (.User e) t) :
    QuietDelta s t ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  obtain ⟨next, entry, ⟨rec, _, _, step⟩, same, routed⟩ :=
    Decode.svc_handoff_with_record imm s ready.1.user
      (StepInt.thisInstrA64_iff.mpr frame.2) ready.2 ready.1.off.mdscr.1
  have ctx := Decode.branchTargetEntry_ctx s entry same ready.1.user ready.1.off
    ready.2.1 frame.1.2.1
  have quiet := Decode.catchQuiet_of_off s entry ready.1.off same
  rw [routed, step] at run
  exact entryQuietJoin same ctx quiet run

end CertiFFI.Card.Execution.Release.Export.Entry
