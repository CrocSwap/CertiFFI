/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.CallContract
public import CertiFFI.Card.Rules.Cycle.Interface.CallContractV2
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.UserView.Interface.Abi

open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CallDecompose
open CertiFFI.Card.Rules.Std.Cycle.Call IsaWitness.Std.UserView.Abi
@[expose] public section

/-- The end of a run of macro steps: the run's last state itself, or an UNFINISHED call from `u`:
a BL-executing step to `u1`, then a run from `u1` to `t` that meets no `CallEndW` at `u1`, at any
intermediate state, or at `t`. -/
def DecomposeEnd {St : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (Terminal : St → Prop) (calls : List (VA × Σ σ : Type, CallContractW σ)) (u t : St) : Prop :=
  u = t ∨
  (∃ u1 m, step u u1 ∧ BlStepW proj calls u u1 ∧ ¬ CallEndW proj Terminal u u1 ∧
    RunUntil step (CallEndW proj Terminal u) m u1 t ∧ ¬ CallEndW proj Terminal u t)

end
end CertiFFI.Card.Rules.Release.Export.CallDecompose
