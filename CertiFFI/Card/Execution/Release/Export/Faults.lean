/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Faults
public import CertiFFI.Card.Execution.Release.Export.Retry

/-! # User L2 (M9) Fault ordering for the SIMD control wrappers and BTI decode. -/

open IsaWitness.Release.Export.Faults (CheckedFaults FaultOrder StaticFaultData)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

namespace FaultOrder

-- CORE: the direct streaming trap always passes the current PC and offset zero,
-- even after the three draws constructing its exception record.

-- CORE: the BTI-enabled case runs the same body after its optional fault call.

-- CORE: the case tags are identical even though the draw list depends on the fields.
theorem fieldCases {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : F → List Nat)
    (h : ∀ x, FaultOrder (E.prog x)) :
    ∀ cs ∈ Impl.FieldReadyBtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.FieldReadyBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact IsaWitness.Release.Export.Faults.FaultOrder.cases E see (ks x) h (Impl.BtiStep.caseOff E see (ks x))
      (by simp [Impl.BtiStep.cases]) real x
  · exact IsaWitness.Release.Export.Faults.FaultOrder.cases E see (ks x) h (Impl.BtiStep.caseOn E see (ks x))
      (by simp [Impl.BtiStep.cases]) real x

theorem guarded {c : Prop} [Decidable c] {t e : Prog} (ht : FaultOrder t) (he : FaultOrder e) :
    FaultOrder (if c then t else e) := by split <;> assumption

end FaultOrder

-- CORE: the inventory selects one witness, including its dependent field type.

theorem CheckedFaults.of_data {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d) (h : StaticFaultData d) (rest : CheckedFaults fs) :
    CheckedFaults (f :: fs) := by
  refine IsaWitness.Release.Export.Faults.CheckedFaults.cons (fullInstance.valid f d eq).toWitness ?_ h rest
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
  split
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans eq)
    rfl
  · rename_i hd
    rw [eq] at hd
    cases hd

end CertiFFI.Card.Execution.Release.Export.Faults
