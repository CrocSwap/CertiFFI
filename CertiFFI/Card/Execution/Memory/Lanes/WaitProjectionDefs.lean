/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.ProjectionLocations

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Effects
namespace CertiFFI.Card.Execution.Memory.Lanes.Wait
set_option autoImplicit false

def Quiet (W : Footprint) : Prop :=
  ∀ l ∈ errorOrderUserLocs, ∀ k ∈ W, LocAlg.overlap l k = false

end CertiFFI.Card.Execution.Memory.Lanes.Wait
