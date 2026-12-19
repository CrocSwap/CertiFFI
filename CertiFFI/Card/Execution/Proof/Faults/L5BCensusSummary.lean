/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Faults.SimpleErrorCalls
public import CertiFFI.Card.Execution.Proof.Faults.SysErrorCalls
public import CertiFFI.Card.Execution.Proof.Faults.ErrorCensusCore
public import CertiFFI.Card.Execution.Proof.Faults.ProfileCensusCore
public import IsaWitness.Cycle.Export.UserFaultOrder

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `L5BCensusSummary` — unified L5B Cycle census & store summary -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

/-- Unified summary of L5B form count and disjointness from L5A structure loads. -/
theorem l5b_store_summary :
    formsStructureStores.length = 16 ∧
    (∀ f ∈ formsStructureStores, f ∉ Lanes.formsStructureLoads) :=
  ⟨formsStructureStores_length, formsStructureStores_disjoint_loads⟩

/-- Any `SimpleErrorForm` with `DrawsSafe` cases is automatically a `ProfileFaultForm`. -/
theorem simpleErrorForm_to_profile {f : Form} {w : FormWitness f}
    (h : SimpleErrorForm w)
    (hsafe : ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (cs.prog real x).DrawsSafe) :
    ProfileFaultForm w :=
  ProfileFaultForm.of_census (simpleErrorForm_to_census h) hsafe

end CertiFFI.Card.Execution.Proof.Faults
