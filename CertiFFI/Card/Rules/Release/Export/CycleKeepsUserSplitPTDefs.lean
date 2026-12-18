/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.CensusDefs

@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open Sail ArmFull

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

/-- The call-site scope: the run scope and the census call condition. -/
def scallPT {α : Type} (u : State) (c : Call α) : Prop := LandScopeQ357S u c ∧ CensusEncQV2 u c

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
