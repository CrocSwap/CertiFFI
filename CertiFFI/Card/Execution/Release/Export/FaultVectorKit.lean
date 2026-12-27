/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.CheckedFpImm

open IsaWitness.Release.Export.Faults (FaultOrder)
open IsaWitness.Release.Export.Faults.FaultOrder (decode)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

theorem FaultOrder.peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ a, FaultOrder (k a)) : FaultOrder (.peek f k) :=
  ⟨fun v => (h v).1, fun _ v => (h v).2 _⟩

theorem FaultOrder.eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b x, FaultOrder (D b x)) :
    ∀ cs ∈ Impl.EodCases.cases D see ks, ∀ (real : Type) [SailReal real] x,
      FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h false x)
  · exact decode see ks (h true x)

-- CORE: failure precedes vector writeback on a rejected layout.
theorem FaultOrder.pairSpec {F : Type} {wide : F → Bool} (selected : (x : F) → Option
    (VectorPermute.Layout (wide x)))
    (dst : F → Fin 32) (width : (x : F) → VectorPermute.Layout (wide x) → Nat)
    (sites : (x : F) → VectorPermute.Layout (wide x) → List Nat)
    (value : (x : F) → (l : VectorPermute.Layout (wide x)) → Regs → BitVec (width x l))
    (reads : ∀ x l, Impl.SimdAccess.ReadsRegs Impl.VectorResult.reads (value x l)) (x : F) :
    FaultOrder ((VectorArithmetic.PairSpec.exec selected dst width sites value reads).prog x) := by
  simp only [VectorArithmetic.PairSpec.exec]
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · apply IsaWitness.Release.Export.Faults.FaultOrder.vector

end CertiFFI.Card.Execution.Release.Export.Faults
