/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.AccessDecode
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.AccessOrdering

/-! # User L2 (M9) Decode a checked FP form at its actual execution or retry state. -/

open IsaWitness.Release.Export.Access (AccessExit CheckedAccess)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Cycle.Proof.User.Syndrome (FormExitFP)
open IsaWitness.Forms IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreComposeMono.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]

/-- Resolve both BTI flags and the dependent witness from the canonical inventory. -/
theorem CheckedAccess.realCons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d) (D : Sign.RealEndOfDecode.Program d.Fields)
    (casesEq : d.cases = Sign.RealEndOfDecode.cases D f.seeIndex)
    (body : ∀ {W : Footprint} {x : State} (R : Type) [SailReal R] [SailReal.Laws R] b a,
      AccessExit W x (D R b a)) (rest : CheckedAccess fs) : CheckedAccess (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · have can : fullInventory g = some (fullInstance.valid g d eq).toWitness := by
      unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
      split
      · rename_i d' hd
        cases Option.some.inj (hd.symm.trans eq)
        rfl
      · rename_i hd
        rw [eq] at hd
        cases hd
    obtain rfl := Option.some.inj (can.symm.trans hw)
    intro W x hs hd cs hc R _ _ a
    change Case d.Fields at cs
    change cs ∈ d.cases at hc
    rw [casesEq] at hc
    simp only [Sign.RealEndOfDecode.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact IsaWitness.Release.Export.Access.AccessExit.decodePrefix hd hs _ (body R false a)
    · exact IsaWitness.Release.Export.Access.AccessExit.decodePrefix hd hs _ (body R true a)
  · exact rest _ tail _ hw

end CertiFFI.Card.Execution.Release.Export.Access
