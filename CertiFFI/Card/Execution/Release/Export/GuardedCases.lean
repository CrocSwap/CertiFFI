/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults

/-! # User L2 (M9) Fault ordering for the guarded and real BTI cases. -/

open IsaWitness.Release.Export.Faults (FaultOrder)
open IsaWitness.Release.Export.Faults.FaultOrder (call closed decode fail)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

namespace FaultOrder

theorem guardedCases {F : Type} (E : Impl.BtiStep.ExecSpec F) (reject : F → Bool)
    (see : Int) (ks : List Nat) (h : ∀ x, FaultOrder (E.prog x)) :
    ∀ cs ∈ GuardedBtiStep.cases E reject see ks,
      ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [GuardedBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (guarded fail (h x))
  · exact decode see ks (guarded fail
      (closed.test (call (fun _ h => h) (fun _ => trivial) (fun _ => h x)) (h x)))

theorem realBtiCases {F : Type} (E : RealBtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ (real : Type) [SailReal real] x, FaultOrder (E.prog real x)) :
    ∀ cs ∈ RealBtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [RealBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h real x)
  · exact decode see ks (closed.test
      (call (fun _ h => h) (fun _ => trivial) (fun _ => h real x)) (h real x))

end FaultOrder
end CertiFFI.Card.Execution.Release.Export.Faults
