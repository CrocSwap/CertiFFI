/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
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
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Exception.Iesb Exception
set_option autoImplicit false
attribute [local instance] stepSupplier

open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

theorem reachedOutcome {f x : State} {drawn : __InstrEnc × BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value) :
    let decode : SailM Unit := __DecodeExecute (real := real) .__A64 w
    ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ BttNotReset t.regs ∧
      RetireOrTaken decode drawn x t ∧ (t.regs.PSTATE.EL = EL0 ↔ ∃ z, decode x = .ok () z) := by
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  have post := (selectedAtReach (real := real) H matched reach hit).1
  obtain ⟨t, kept, result, level⟩ := releaseSuffix drawn phase cfg post
  exact ⟨t, topOfOutcome reach H.ready.cfg.debugOff result, kept, result, level⟩

theorem selectedIff (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let decode : SailM Unit := __DecodeExecute (real := real) .__A64 w
    let retired := cycleA64Word s = some w ∧ ∃ drawn f x, ReachExec s f x drawn w ∧
      WordResult (inventory bytePrograms k) w x ∧
      ∃ a b, decode x = .ok () a ∧ retireEvent a = .ok () b ∧ userEnd b = .ok () t
    let exceptional :=
      (∃ req, cycleDraws s = .ok req s ∧
        TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) ∨
      (cycleA64Word s = some w ∧ ∃ drawn f x, ReachExec s f x drawn w ∧
        WordResult (inventory bytePrograms k) w x ∧ ∃ ex a, decode x = .error (.User ex) a ∧
          ((IsExceptionTaken ex = true ∧ userEnd a = .ok () t) ∨
           (ex = .Error_Undefined () ∧ execHandler drawn.1 drawn.2 ex a =
             .error (.User (.Error_ExceptionTaken ())) t)))
    (t.regs.PSTATE.EL = EL0 ↔ retired) ∧
      (t.regs.PSTATE.EL ≠ EL0 ↔ exceptional) ∧ ¬ (retired ∧ exceptional) := by
  intro decode retired exceptional
  have normal : t.regs.PSTATE.EL = EL0 ↔ retired := by
    constructor
    · intro user
      obtain ⟨seen, _, drawn, f, x, u, v, reach, word, run⟩ :=
        selectedRetire H matched aligned view hit ok user
      exact ⟨seen, drawn, f, x, reach, word, u, v, run⟩
    · rintro ⟨_, _, _, _, reach, _, a, _, ran, _⟩
      obtain ⟨z, top, _, _, level⟩ := reachedOutcome (real := real) H matched reach hit
      rw [ok] at top
      cases top
      exact level.mpr ⟨a, ran⟩
  have fault : exceptional → t.regs.PSTATE.EL ≠ EL0 := by
    rintro (⟨req, draw, taken⟩ | ⟨_, _, _, _, reach, _, _, _, bad, _⟩)
    · exact (preempted H matched aligned view ok (takenNoWord draw taken)).1
    · obtain ⟨z, top, _, _, level⟩ := reachedOutcome (real := real) H matched reach hit
      rw [ok] at top
      cases top
      intro user
      obtain ⟨a, ran⟩ := level.mp user
      change decode _ = .ok () a at ran
      rw [ran] at bad
      cases bad
  refine ⟨normal, ⟨?_, fault⟩, fun h => fault h.2 (normal.mpr h.1)⟩
  intro upper
  obtain ⟨z, top, _, path⟩ := sveCycleFacts real H matched aligned view k hit
  rw [ok] at top
  cases top
  rcases path with ⟨_, poll⟩ | ⟨seen, drawn, f, x, reach, _, word, exit⟩
  · exact .inl poll
  · rcases exit with good | bad
    · exact (upper (normal.mpr ⟨seen, drawn, f, x, reach, word, good⟩)).elim
    · exact .inr ⟨seen, drawn, f, x, reach, word, bad⟩

end CertiFFI.Card.Execution.Std.SveV1
