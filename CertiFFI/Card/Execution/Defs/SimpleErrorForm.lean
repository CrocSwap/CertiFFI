/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.User.Faults.SimpleCallKinds
public import IsaWitness.Cycle.Interface.UserRoutes

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User.Faults IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

/-- A form witness whose calls stay within `simpleErrorKinds` and whose cases satisfy
`ErrorOrder`. -/
def SimpleErrorForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ w.effects.calls, k ∈ simpleErrorKinds) ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, ErrorOrder (cs.prog real x)

end CertiFFI.Card.Execution.Proof.Faults
