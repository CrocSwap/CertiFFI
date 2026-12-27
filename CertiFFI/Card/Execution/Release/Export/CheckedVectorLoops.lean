/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

open IsaWitness.Release.Export.Faults (CheckedFaults FaultOrder)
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
  · exact IsaWitness.Release.Export.Faults.FaultOrder.cases (E.forCarrier real) see ks (h real) _ (List.Mem.head _) real x
  · exact IsaWitness.Release.Export.Faults.FaultOrder.cases (E.forCarrier real) see ks (h real) _ (List.Mem.tail _ (List.Mem.head
      _)) real x
end FaultOrder

def formsVectorLoops : List Form :=
  [VectorArithmetic.SdotVector.form, VectorArithmetic.UdotVector.form,
      VectorArithmetic.SdotElement.form, VectorArithmetic.UdotElement.form,
      VectorArithmetic.Urecpe.form, VectorArithmetic.Ursqrte.form]

theorem checkedVectorLoops : CheckedFaults formsVectorLoops := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SdotVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UdotVector.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SdotElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UdotElement.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Urecpe.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Ursqrte.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  · exact ⟨by decide +kernel, by
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases
        intro b x
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded
        · apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
          · apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW
            apply IsaWitness.Release.Export.Faults.FaultOrder.adv
            refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => ?_
            apply Impl.RangeTransfer.program_property FaultOrder
            · intro i a k hk
              exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (hk _))
            · intro a
              apply IsaWitness.Release.Export.Faults.FaultOrder.writeV
          · exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail
        · exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases
        intro b x
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded
        · apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
          · apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW
            apply IsaWitness.Release.Export.Faults.FaultOrder.adv
            refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => ?_
            apply Impl.RangeTransfer.program_property FaultOrder
            · intro i a k hk
              exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (hk _))
            · intro a
              apply IsaWitness.Release.Export.Faults.FaultOrder.writeV
          · exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail
        · exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases
        intro b x
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded
        · apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
          · apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW
            apply IsaWitness.Release.Export.Faults.FaultOrder.adv
            refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => ?_
            apply Impl.RangeTransfer.program_property FaultOrder
            · intro i a k hk
              exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (hk _))
            · intro a
              apply IsaWitness.Release.Export.Faults.FaultOrder.writeV
          · exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail
        · exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases
        intro b x
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded
        · apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
          · apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW
            apply IsaWitness.Release.Export.Faults.FaultOrder.adv
            refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => ?_
            apply Impl.RangeTransfer.program_property FaultOrder
            · intro i a k hk
              exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (hk _))
            · intro a
              apply IsaWitness.Release.Export.Faults.FaultOrder.writeV
          · exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail
        · exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.carrierCases
        intro real _ x
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.adv
          refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => IsaWitness.Release.Export.Faults.FaultOrder.choice fun _ => IsaWitness.Release.Export.Faults.FaultOrder.closed.bump ?_
          apply Impl.RangeTransfer.program_property FaultOrder
          · intro i a k hk
            apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps
            exact hk _
          · intro a
            apply IsaWitness.Release.Export.Faults.FaultOrder.writeV⟩
  · exact ⟨by decide +kernel, by
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.carrierCases
        intro real _ x
        apply CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.adv
          refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.peek fun _ => IsaWitness.Release.Export.Faults.FaultOrder.choice fun _ => IsaWitness.Release.Export.Faults.FaultOrder.closed.bump ?_
          apply Impl.RangeTransfer.program_property FaultOrder
          · intro i a k hk
            apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps
            exact hk _
          · intro a
            apply IsaWitness.Release.Export.Faults.FaultOrder.writeV⟩

end CertiFFI.Card.Execution.Release.Export.Faults
