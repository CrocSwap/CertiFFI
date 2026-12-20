/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Route.Finish
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Route.EndpointProof

public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open ProgramWitness ArchWitness OSWitness.Deploy OSWitness.Contract
set_option autoImplicit false
set_option maxRecDepth 20000

/-- One model path from the synthetic seal state through first comparator
return. This establishes non-vacuity for the specified deployment. -/
theorem modelJoint (D : DeploymentConstraints record.os) :
    Paths.Joint (setup tables) (input tables) record D comparatorImage := by
  obtain ⟨xs,t,steps,_,early,visit,pc,enc⟩ := Places.journey
  exact atGoal D steps early visit pc enc Places.finalEndpoint

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
