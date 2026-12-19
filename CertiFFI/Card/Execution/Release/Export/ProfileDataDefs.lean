/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.CensusConditions

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Release.Export.Profile
set_option autoImplicit false

def ProfileData {f : Form} (d : FormData f) : Prop :=
  (∀ k ∈ d.calls, k ∉ censusExcludedCalls) ∧ CallKind.takeException ∉ d.calls ∧
  ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, ProfileOrder (cs.prog real x)

end CertiFFI.Card.Execution.Release.Export.Profile
