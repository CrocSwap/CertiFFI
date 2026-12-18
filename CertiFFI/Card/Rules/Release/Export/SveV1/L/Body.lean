/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveAbortExit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Exit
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

open Leak.TypedMem
variable {s f x u z t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {idx : Int}
    {p : BytePlan}

theorem loadAbortEffects {a : AccessDescriptor} {va : BitVec 64}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (same : u.regs = Register.SEE.set idx x.regs)
    (pre : Quiet dataVATraceV3 s u) (exec : ExecW u u)
    (kind : a.acctype = .AccessType_SVE) (trace : SveAbortTrace va a u.regs z)
    (idle : Register.SPESampleInFlight.get z.regs = false)
    (fault : TransferFault dataVATraceV3 u z p false) (done : userEnd z = .ok () t) :
    TransferFault dataVATraceV3 s t p false ∧ t.regs.PSTATE.EL ≠ EL0 ∧ LoadFacts.entryZ s t := by
  obtain ⟨before, el, rec, regs, ctx, quiet, take⟩ := loadAbortCut exec kind trace
  have cfg : CycleSynchronousEntryConfig before.regs := by rw [regs]; exact exec.2.1.1
  obtain ⟨_, _, ne⟩ := abortExit exec.1 exec.2.1 kind trace
  obtain ⟨_, level, _⟩ := endControls idle done
  refine ⟨?_, fun eq => ne (level.symm.trans eq),
    loadExecTakenZ H matched reach (regs.trans same) ctx quiet cfg take idle done⟩
  obtain ⟨⟨δ, log⟩, nil⟩ := takenEvents idle done
  have post : Quiet dataVATraceV3 z t :=
    ⟨δ, log, by rw [← eventDelta_of_append log]; exact nil⟩
  have wrap {ids} (o : Observed dataVATraceV3 u z p false ids) :
      Observed dataVATraceV3 s t p false ids := by
    obtain ⟨xs, eq, rows⟩ := o
    obtain ⟨⟨ys, all⟩, kept⟩ := pre.around (EventsPrefix.of_append eq) post
    exact ⟨ys, all, by rw [← eventDelta_of_append all, kept, eventDelta_of_append eq, rows]⟩
  rcases fault with empty | ⟨ids, i, rest, split, o⟩
  · exact .inl (wrap empty)
  · exact .inr ⟨ids, i, rest, split, wrap o⟩

end CertiFFI.Card.Rules.Std.SveV1
