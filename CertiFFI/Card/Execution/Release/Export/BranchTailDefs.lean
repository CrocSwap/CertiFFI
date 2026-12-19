/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

def BranchTail (p : Prog) : Prop :=
  ∀ {W : Footprint} {x t : State}, W.Pairwise Exception.Disj → ProgSetsSat (CensusSet W) p →
    p.FramesOK → ExecW x t → ∃ u, p.run t = .ok () u

end CertiFFI.Card.Execution.Release.Export.Faults
