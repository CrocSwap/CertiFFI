/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

namespace FaultOrder
-- CORE: specialize the BTI case to its carrier before invoking the ordinary case proof.
theorem carrierCases {F : Type} (E : RealBtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ (real : Type) [SailReal real] x, FaultOrder (E.prog real x)) :
    ∀ cs ∈ RealBtiStep.cases E see ks, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real
        x) := by
  intro cs hc real _ x
  simp only [RealBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact FaultOrder.cases (E.forCarrier real) see ks (h real) _ (List.Mem.head _) real x
  · exact FaultOrder.cases (E.forCarrier real) see ks (h real) _ (List.Mem.tail _ (List.Mem.head
      _)) real x
end FaultOrder

def formsVectorLoops : List Form :=
  [VectorArithmetic.SdotVector.form, VectorArithmetic.UdotVector.form,
      VectorArithmetic.SdotElement.form, VectorArithmetic.UdotElement.form,
      VectorArithmetic.Urecpe.form, VectorArithmetic.Ursqrte.form]

theorem checkedVectorLoops : CheckedFaults formsVectorLoops := by
  refine
    CheckedFaults.of_data VectorArithmetic.SdotVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UdotVector.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.SdotElement.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.UdotElement.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Urecpe.data rfl ?_ <|
    CheckedFaults.of_data VectorArithmetic.Ursqrte.data rfl ?_ <|
    CheckedFaults.nil
  · exact ⟨by decide +kernel, by
        apply FaultOrder.eodCases
        intro b x
        apply FaultOrder.guarded
        · apply FaultOrder.closed.test
          · apply FaultOrder.eodW
            apply FaultOrder.adv
            refine FaultOrder.peek fun _ => FaultOrder.peek fun _ => FaultOrder.peek fun _ => ?_
            apply Impl.RangeTransfer.program_property FaultOrder
            · intro i a k hk
              exact FaultOrder.closed.bump (FaultOrder.closed.bump (hk _))
            · intro a
              apply FaultOrder.writeV
          · exact FaultOrder.eodW b FaultOrder.fail
        · exact FaultOrder.eodW b FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.eodCases
        intro b x
        apply FaultOrder.guarded
        · apply FaultOrder.closed.test
          · apply FaultOrder.eodW
            apply FaultOrder.adv
            refine FaultOrder.peek fun _ => FaultOrder.peek fun _ => FaultOrder.peek fun _ => ?_
            apply Impl.RangeTransfer.program_property FaultOrder
            · intro i a k hk
              exact FaultOrder.closed.bump (FaultOrder.closed.bump (hk _))
            · intro a
              apply FaultOrder.writeV
          · exact FaultOrder.eodW b FaultOrder.fail
        · exact FaultOrder.eodW b FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.eodCases
        intro b x
        apply FaultOrder.guarded
        · apply FaultOrder.closed.test
          · apply FaultOrder.eodW
            apply FaultOrder.adv
            refine FaultOrder.peek fun _ => FaultOrder.peek fun _ => FaultOrder.peek fun _ => ?_
            apply Impl.RangeTransfer.program_property FaultOrder
            · intro i a k hk
              exact FaultOrder.closed.bump (FaultOrder.closed.bump (hk _))
            · intro a
              apply FaultOrder.writeV
          · exact FaultOrder.eodW b FaultOrder.fail
        · exact FaultOrder.eodW b FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.eodCases
        intro b x
        apply FaultOrder.guarded
        · apply FaultOrder.closed.test
          · apply FaultOrder.eodW
            apply FaultOrder.adv
            refine FaultOrder.peek fun _ => FaultOrder.peek fun _ => FaultOrder.peek fun _ => ?_
            apply Impl.RangeTransfer.program_property FaultOrder
            · intro i a k hk
              exact FaultOrder.closed.bump (FaultOrder.closed.bump (hk _))
            · intro a
              apply FaultOrder.writeV
          · exact FaultOrder.eodW b FaultOrder.fail
        · exact FaultOrder.eodW b FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.carrierCases
        intro real _ x
        apply FaultOrder.guarded
        · exact FaultOrder.fail
        · apply FaultOrder.adv
          refine FaultOrder.peek fun _ => FaultOrder.choice fun _ => FaultOrder.closed.bump ?_
          apply Impl.RangeTransfer.program_property FaultOrder
          · intro i a k hk
            apply FaultOrder.closed.bumps
            exact hk _
          · intro a
            apply FaultOrder.writeV⟩
  · exact ⟨by decide +kernel, by
        apply FaultOrder.carrierCases
        intro real _ x
        apply FaultOrder.guarded
        · exact FaultOrder.fail
        · apply FaultOrder.adv
          refine FaultOrder.peek fun _ => FaultOrder.choice fun _ => FaultOrder.closed.bump ?_
          apply Impl.RangeTransfer.program_property FaultOrder
          · intro i a k hk
            apply FaultOrder.closed.bumps
            exact hk _
          · intro a
            apply FaultOrder.writeV⟩

end CertiFFI.Card.Execution.Release.Export.Faults
