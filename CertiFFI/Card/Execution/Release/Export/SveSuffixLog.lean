/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.L4.IrqNoDataV3
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Selected
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.Release.Export.UserSveInterrupt
public import IsaWitness.Cycle.Interface.SveV1.MDecode
public import CertiFFI.Card.Execution.Release.Export.SveExit
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.Release.Export.SveV1.Step

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView Leak IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Cycle.L3A
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem suffixLog {x t : State} {decode : SailM Unit} {drawn : __InstrEnc × BitVec 32}
    (post : RegisterExit (decode x))
    (sync : ∀ z, decode x = .error (.User (.Error_Undefined ())) z →
      CycleSynchronousEntryConfig z.regs)
    (exit : RetireOrTaken decode drawn x t) :
    let z := resultState (decode x)
    EventsPrefix z t ∧ dataVATraceV3 (eventDelta z t) = [] := by
  dsimp only
  rcases exit with ⟨z, u, run, pmu, done⟩ | ⟨ex, z, run, h⟩
  · rw [run]
    cases post with
    | normal _ eq phase =>
      rw [run] at eq
      cases eq
      obtain ⟨pre, _, quiet⟩ := retire_noDataV3 phase.1 pmu done
      exact ⟨pre, quiet⟩
    | undef _ eq _ | taken _ eq _ => rw [run] at eq; cases eq
  · rw [run]
    cases post with
    | normal _ eq _ => rw [run] at eq; cases eq
    | undef _ eq phase =>
      rw [run] at eq
      cases eq
      rcases h with ⟨bad, _⟩ | ⟨_, handler⟩
      · cases bad
      exact undefinedEvents phase (sync _ run) handler
    | taken _ eq phase =>
      rw [run] at eq
      cases eq
      rcases h with ⟨_, done⟩ | ⟨bad, _⟩
      · exact takenEvents phase.1 done
      cases bad

theorem releaseLog {x t : State} {decode : SailM Unit} {drawn : __InstrEnc × BitVec 32}
    {idx : Int} (cfg : CycleSynchronousEntryConfig x.regs)
    (release : RegisterRelease x idx decode) (exit : RetireOrTaken decode drawn x t) :
    let z := resultState (decode x)
    EventsPrefix z t ∧ dataVATraceV3 (eventDelta z t) = [] := by
  refine suffixLog release.outcome ?_ exit
  intro z bad
  cases release.terminal with
  | normal _ eq _ => rw [eq] at bad; cases bad
  | undef _ eq same =>
    rw [eq] at bad
    cases bad
    rw [same]
    exact cfg
  | taken _ eq _ _ => rw [eq] at bad; cases bad

end CertiFFI.Card.Execution.Std.SveV1
