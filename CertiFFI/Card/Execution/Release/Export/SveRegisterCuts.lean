/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.EventsPrefix
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3Straddle
public import CertiFFI.Card.Execution.Release.Export.SveRegisterLog
public import CertiFFI.Card.Execution.Release.Export.SveSuffixLog
public import IsaWitness.Release.Export.UserSvePhase
public import CertiFFI.Card.Execution.Release.Export.SveSelected
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Fetch
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

import IsaWitness.ModelIface.Step.Export.HalfA4
public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Exception.Iesb Exception
set_option autoImplicit false
attribute [local instance] stepSupplier
open Leak IsaWitness.Std.Leak
set_option maxRecDepth 18000

variable {real : Type} [SailReal real] {s f x t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}
  {drawn : __InstrEnc × BitVec 32}

theorem registerCuts (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (reg : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (reach : ReachExec s f x drawn w)
    (release : RegisterRelease x k.desc.see (__DecodeExecute (real := real) .__A64 w))
    (exit : RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t) :
    let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)
    EventsPrefix s t ∧ EventsPrefix x z ∧ EventsPrefix z t ∧
      dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x z) ∧
      dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨ready, phase, enc, mt⟩ := reachedRegister H reach matched
  have same := registerStateEvents reg hit (ready k) phase enc mt real
  obtain ⟨body, _, nil⟩ := IsaWitness.ModelIface.Step.Leak.L3A.noDataV3_of_events_eq same
  obtain ⟨post, quiet⟩ := releaseLog (reachedPhase H reach).2 release exit
  obtain ⟨ys, eq⟩ := post
  obtain ⟨all, trace⟩ := (reachQuiet H reach host aligned view).around body
    (t := t) ⟨ys, eq, by rw [← eventDelta_of_append eq]; exact quiet⟩
  exact ⟨all, body, ⟨ys, eq⟩, trace, trace.trans nil⟩

open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)

theorem registerCycleLogOf (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (reg : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (cycle : CycleResult real (inventory bytePrograms) k s w)
    (post : ∀ {f x drawn}, ReachExec s f x drawn w →
      RegisterRelease x k.desc.see (__DecodeExecute (real := real) .__A64 w)) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ((cycleA64Word s = none ∧ t.regs.PSTATE.EL ≠ EL0) ∨ cycleA64Word s = some w) := by
  obtain ⟨u, run, _, h⟩ := cycle
  rw [ok] at run
  cases run
  rcases h with ⟨absent, req, _, poll⟩ | ⟨seen, draw, f, x, reach, _, _, exit⟩
  · obtain ⟨pre, _, nil⟩ := pollEvents H matched poll
    exact ⟨pre, nil, .inl ⟨absent, (preempted H matched aligned view ok absent).1⟩⟩
  · obtain ⟨pre, _, _, _, nil⟩ :=
      registerCuts H matched host aligned view reg hit reach (post reach) exit
    exact ⟨pre, nil, .inr seen⟩

end CertiFFI.Card.Execution.Std.SveV1
