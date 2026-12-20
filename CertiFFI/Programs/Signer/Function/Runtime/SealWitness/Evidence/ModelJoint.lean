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

open OSWitness.Machine OSWitness.Standard.SealStep Paths.Generated

/-- Model-only run membership. Project generated user cycles from the synthetic
seal state, keeping its kernel fixed. This gives no certificate of a real run. -/
@[expose] noncomputable def modelRuns (x : RealRun) : Prop :=
  ∃ xs t, Steps state xs t ∧
    x = runOf record.vvar record.vdso record.fa record.main state (edges record.main t xs) kernel

/-- The standard signer deployment with synthetic launch parameters and the
feature view of the generated state. Only model runs are selected. -/
@[expose] noncomputable def modelDeployment : DeploymentConstraints record.os :=
  signerD record [] (fun _ => []) (IsaWitness.Std.featureAt state.regs) modelRuns

/-- The model deployment admits the generated prefix to the comparator.
The joint separately exercises the window through return under this same D. -/
theorem modelDeploymentJoint :
    Paths.Joint (setup tables) (input tables) record modelDeployment comparatorImage ∧
      ∃ x, modelDeployment.Executes x ∧ (x.states record.main).length = 585 := by
  refine ⟨modelJoint modelDeployment, ?_⟩
  obtain ⟨xs,t,steps,len,_⟩ := Places.journey
  refine ⟨_, ⟨xs,t,steps,rfl⟩, ?_⟩
  have h := congrArg List.length (Paths.Generated.states record.main steps)
  simp only [List.length_cons, List.length_append, len] at h
  simpa only [runOf, ite_true] using Nat.add_right_cancel h

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
