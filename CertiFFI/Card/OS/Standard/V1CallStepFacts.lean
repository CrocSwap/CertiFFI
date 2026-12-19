/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.Standard.V1CallStep
public import OSWitness.Standard.CallEventsFacts
@[expose] public noncomputable section
namespace CertiFFI.Card.OS.Standard.Call
open OSWitness.Standard.Call
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}

theorem callProj_mem (k : O.K) (s : State) :
    (callProj O (.running k s)).mem = O.space.content k (userSide s) := rfl

theorem callContent_running (k : O.K) (s : State) :
    callContent O (.running k s) = O.space.content k (userSide s) := rfl

end CertiFFI.Card.OS.Standard.Call
end
