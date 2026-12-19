/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.ReceiptTransport
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Handler
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Selected
import IsaWitness.Cycle.Export.S3V2Surge
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

theorem handlerReady (m : SailM Unit) {s : State} (drawn : __InstrEnc × BitVec 32)
    (safe : AvoidsSErrorAt m s) (noSee : Decode.NoSee (m s))
    (frame : ∀ ex t, m s = .error (.User ex) t →
      (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true →
      CycleSynchronousEntryConfig t.regs ∧ KernelMaintainedCfg t.regs)
    (ex : exception) (t : State) (ran : m s = .error (.User ex) t)
    (nt : IsExceptionTaken ex ≠ true) (phase : CycleExecReady t) :
    NoME (execHandler drawn.1 drawn.2 ex) t ∧ AvoidsSErrorAt (execHandler drawn.1 drawn.2 ex) t ∧
      StepInt.CycleEpilogueReady (stateOf (execHandler drawn.1 drawn.2 ex t)) := by
  apply handlerReadyOf m drawn safe noSee ex t ran nt phase
  intro trap
  obtain ⟨cfg, kernel⟩ := frame ex t ran trap
  obtain ⟨u, actual, _, _, epi⟩ :=
    IsaWitness.Export.S3V2Surge.undefined_entryV2 t phase cfg kernel drawn.1 drawn.2 ex trap
  exact ⟨u, actual, (cycleEpilogueReady_iff u).2
    ⟨epi.1, fun e => (cycleEndRouting_iff u).2 (epi.2 e)⟩⟩

theorem releaseOutcome {s : State} {idx : Int} {m : SailM Unit}
    (release : RegisterRelease s idx m) :
    AvoidsSErrorAt m s ∧ Decode.NoSee (m s) ∧
      CycleOutcomeReady CycleExecReady StepInt.CycleEpilogueReady (m s) := by
  refine ⟨?_, release.noSee, ?_⟩
  · intro b t
    cases release.outcome with
    | normal _ eq _ | taken _ eq _ | undef _ eq _ => rw [eq]; exact fun bad => by cases bad
  · cases release.outcome with
    | normal _ eq ready | undef _ eq ready => rw [eq]; exact ready
    | taken z eq ready =>
      rw [eq]
      exact (cycleEpilogueReady_iff z).2 ⟨ready.1, fun e => (cycleEndRouting_iff z).2 (ready.2 e)⟩

end CertiFFI.Card.Execution.Std.SveV1
