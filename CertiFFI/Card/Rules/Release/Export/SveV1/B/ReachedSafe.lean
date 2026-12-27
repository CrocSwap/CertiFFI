/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveSelectedOutcome
public import IsaWitness.Release.Export.SveTop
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
open IsaWitness.Std.SveV1 (fetchQuery reachedOutcome)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Exception.Iesb Exception
set_option autoImplicit false
attribute [local instance] stepSupplier

open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

theorem reachedSafe {f x : State} {drawn : __InstrEnc × BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value) :
    select w none = some (.extra k) ∧ WordResult (inventory bytePrograms k) w x ∧
    NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
    KeepsBtt (__TopLevel (real := real) ()) s := by
  have sel := (fetchQuery hit).1
  obtain ⟨t, top, kept, _⟩ := reachedOutcome (real := real) H matched reach hit
  refine ⟨sel, selectedWord sel ((reachedReady H reach).1 k), ?_, ?_, ?_⟩
  · unfold NoME
    rw [top]
    rfl
  · intro b u
    rw [top]
    exact fun h => by cases h
  · intro _
    rw [top]
    exact kept

end CertiFFI.Card.Rules.Std.SveV1
