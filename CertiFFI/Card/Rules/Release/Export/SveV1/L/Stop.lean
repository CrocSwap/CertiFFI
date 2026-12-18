/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Gate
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

theorem byteStopEffects {s f x t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {decode : SailM Unit} {idx : Int}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (reach : ReachExec s f x drawn w)
    (stop : ByteStopL { x with regs := Register.SEE.set idx x.regs } (decode x))
    (exit : RetireOrTaken decode drawn x t) :
    Quiet dataVATraceV3 s t ∧ t.regs.PSTATE.EL ≠ EL0 ∧ LoadFacts.entryZ s t := by
  obtain ⟨phase, sync⟩ := reachedPhase H reach
  have pre := reachQuiet H reach host aligned view
  obtain ⟨ps, _, _, _, bank, _, _, length, _⟩ := fetchView H reach
  have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready idx phase
  have finish (a z : State) (el : BitVec 2) (rec : ExceptionRecord)
      (ra : a.regs = Register.SEE.set idx x.regs) (ea : a.events = x.events)
      (ctx : Iesb.EntryCtx el a) (quiet : CatchQuiet a)
      (run : AArch64_TakeException el rec a.regs._PC 0 a =
        .error (.User (.Error_ExceptionTaken ())) z)
      (tail : z = t ∨ userEnd z = .ok () t) :
      Quiet dataVATraceV3 s t ∧ t.regs.PSTATE.EL ≠ EL0 ∧ LoadFacts.entryZ s t := by
    have receipt := ((_root_.IsaWitness.Std.Exception.Iesb.takeException_observed
      el rec a.regs._PC 0 a ctx quiet).2 _ _ run).2
    obtain ⟨spe, lvl⟩ := entrySpeL ctx.el_ne0 receipt
    have idle := spe.trans (show Register.SPESampleInFlight.get a.regs = false by
      rw [ra]; exact phase.1.off.speIdle)
    have events := (takeException_events el rec _ _ a z ctx quiet _ run).trans ea
    have after : Quiet dataVATraceV3 z t ∧ t.regs.PSTATE.EL = z.regs.PSTATE.EL ∧
        t.regs._Z = z.regs._Z := by
      rcases tail with rfl | done
      · exact ⟨Quiet.ofEvents rfl, rfl, rfl⟩
      obtain ⟨_, level, _, _, regs, _⟩ := endControls idle done
      obtain ⟨⟨log, eq⟩, nil⟩ := takenEvents idle done
      exact ⟨⟨log, eq, by rw [← eventDelta_of_append eq]; exact nil⟩, level, regs⟩
    refine ⟨?_, fun eq => ctx.el_ne0 (lvl.symm.trans (after.2.1.symm.trans eq)), ?_⟩
    · obtain ⟨⟨δ, log⟩, empty⟩ := pre.around (EventsPrefix.of_eq events) after.1
      refine ⟨δ, log, ?_⟩
      rw [← eventDelta_of_append log, empty]
      simp [eventDelta, events, dataVATraceV3]
    · refine loadTakenZ ctx quiet ?_ ?_ ?_ ?_ run after.2.2
      · rw [ra]; exact sync
      · rw [ra]; exact (congrArg ProcState.EL ps).trans H.ready.el0
      · rw [ra]; exact length.trans (matchedLength matched)
      · rw [ra]; exact bank
  rcases stop with ⟨a, same, undef⟩ | ⟨a, el, rec, same, ctx, quiet, take⟩
  · rcases exit with ⟨_, _, ok, _⟩ | ⟨ex, u, bad, tail⟩
    · rw [undef] at ok; cases ok
    rw [undef] at bad
    cases bad
    rcases tail with ⟨h, _⟩ | ⟨_, handler⟩
    · cases h
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1 seen
    have cfg : CycleSynchronousEntryConfig a.regs := by rw [same.1]; exact sync
    obtain ⟨b, el, rec, frame, ctx, quiet, run⟩ := undefinedRun live cfg handler
    rw [← frame.1] at run
    exact finish b t el rec (frame.1.trans same.1) (frame.2.2.2.trans same.2.2.2)
      ctx quiet run (.inl rfl)
  · have obs := _root_.IsaWitness.Std.Exception.Iesb.takeException_observed
      el rec a.regs._PC 0 a ctx quiet
    rcases exit with ⟨z, _, ok, _⟩ | ⟨ex, z, bad, tail⟩
    · exact (obs.1 () z (take.symm.trans ok)).elim
    have run := take.symm.trans bad
    obtain ⟨rfl, _⟩ := obs.2 ex z run
    rcases tail with ⟨_, done⟩ | ⟨h, _⟩
    · exact finish a z el rec same.1 same.2.2.2 ctx quiet run (.inr done)
    · cases h

end CertiFFI.Card.Rules.Std.SveV1
