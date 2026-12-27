/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults
public import CertiFFI.Card.Execution.Release.Export.AccessDecode

/-! # User L2 (M9) FP immediates reject before writing their vector result. -/

open IsaWitness.Release.Export.Access (AccessExit CheckedAccess TrapProjection)
open IsaWitness.Release.Export.Access.AccessExit (checkAdvSimd writeV)
open IsaWitness.Release.Export.Faults (CheckedFaults FaultOrder)
open IsaWitness.Release.Export.Faults.FaultOrder (adv call closed decode writeV)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.VectorLogical
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

theorem FaultOrder.eodW {p : Prog} (bti : Bool) (h : FaultOrder p) :
    FaultOrder (Impl.EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact closed.test (call (fun _ h => h) (fun _ => trivial) (fun _ => h)) h

theorem FaultOrder.realCases {F : Type} (D : ScalarFP.Sign.RealEndOfDecode.Program F)
    (see : Int) (h : ∀ (real : Type) [SailReal real] b x, FaultOrder (D real b x)) :
    ∀ cs ∈ ScalarFP.Sign.RealEndOfDecode.cases D see,
      ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [ScalarFP.Sign.RealEndOfDecode.cases, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see [] (h real false x)
  · exact decode see [] (h real true x)

theorem FaultOrder.imm (wide : Bool) (d : Fin 32) (v : BitVec (dataSize wide)) :
    FaultOrder (writeImm wide d v) :=
  adv (writeV d (fun _ => v))

def formsFpImm : List Form := [FmovHalfImmediate.form, FmovImmediate.form]

theorem checkedFpImmFaults : CheckedFaults formsFpImm := by
  refine CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data FmovHalfImmediate.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data FmovImmediate.data rfl ?_ IsaWitness.Release.Export.Faults.CheckedFaults.nil
  · refine ⟨by decide +kernel, CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.realCases FmovHalfImmediate.body _ ?_⟩
    intro real _ b a
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.imm _ _ _))
      (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail)
  · refine ⟨by decide +kernel, CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.realCases FmovImmediate.body _ ?_⟩
    intro real _ b a
    unfold FmovImmediate.body fullProgram
    apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bump
    split
    · exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail
    · exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps _ (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.imm _ _ _))

end CertiFFI.Card.Execution.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.Access
open CertiFFI.Card.Execution.Release.Export.Faults (formsFpImm)
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal

variable [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreComposeMono.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]

omit [RestoreComposeMono.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves] in
theorem AccessExit.imm {W : Footprint} {x : State} (tr : TrapProjection)
    (wide : Bool) (d : Fin 32) (v : BitVec (dataSize wide)) : AccessExit W x (writeImm wide d v) :=
  checkAdvSimd tr (writeV d fun _ => v)

theorem checkedFpImm (tr : TrapProjection) : CheckedAccess formsFpImm := by
  refine CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FmovHalfImmediate.data rfl FmovHalfImmediate.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FmovImmediate.data rfl FmovImmediate.body rfl ?_ IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b a
    exact IsaWitness.Release.Export.Access.AccessExit.closed.test (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.imm tr _ _ _))
      (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined)
  · intro W x R _ _ b a
    unfold FmovImmediate.body fullProgram
    apply IsaWitness.Release.Export.Access.AccessExit.closed.bump
    split
    · exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    · exact IsaWitness.Release.Export.Access.AccessExit.closed.bumps _ (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b (CertiFFI.Card.Execution.Release.Export.Access.AccessExit.imm tr _ _ _))

end CertiFFI.Card.Execution.Release.Export.Access
