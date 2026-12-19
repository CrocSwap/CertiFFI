/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SvePreempt
public import CertiFFI.Card.Execution.Release.Export.SveTop
public import IsaWitness.Release.Export.UserSveReady
public import IsaWitness.Release.Export.SveV1.B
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
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Exception.Iesb Exception
set_option autoImplicit false
attribute [local instance] stepSupplier

open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)

theorem selectedCycle {real : Type} [SailReal real]
    {k : DeltaKey} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {w : BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& k.desc.mask = k.desc.value)
    (run : ∀ {f x drawn}, ReachExec s f x drawn w →
      ∃ t, BttNotReset t.regs ∧
        RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t) :
    CycleResult real (inventory bytePrograms) k s w := by
  obtain ⟨req, u, draw, poll | taken⟩ := matchedPoll H matched
  · have obs := (observedView H draw poll aligned).mpr view
    obtain ⟨drawn, f, x, reach⟩ := observedReach H obs
    obtain ⟨t, kept, outcome⟩ := run reach
    have word := selectedWord (fetchQuery hit).1 ((reachedReady H reach).1 k)
    exact ⟨t, topOfOutcome reach H.ready.cfg.debugOff outcome, kept,
      .inr ⟨obs, drawn, f, x, reach, (fetchQuery hit).1, word, outcome⟩⟩
  · have absent := takenNoWord draw taken
    have ok := topLevelOfInterrupt (real := real) H.ready.cfg.debugOff draw taken
    have kept := (preempted H matched aligned view ok absent).2.1
    exact ⟨u, ok, kept, .inl ⟨absent, req, draw, taken⟩⟩

end CertiFFI.Card.Execution.Std.SveV1
