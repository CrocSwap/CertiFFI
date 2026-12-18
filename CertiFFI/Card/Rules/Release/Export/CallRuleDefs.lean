/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.CallContractV2
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.UserView.Interface.Abi

open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CallRule
open CertiFFI.Card.Rules.Std.Cycle.Call IsaWitness.Std.UserView.Abi

@[expose] public section

/-- Every BL-executing step from `s` enters contract `C` for `target` with ghost state `g`. -/
def BlEntryW {St σ : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (Resv : CallViewW → Nat → Prop) (target : VA) (C : CallContractW σ) (g : σ) (s : St) : Prop :=
  ∀ u, step s u → (proj u).pc = target →
    CallEntryW proj Resv target C u ((proj s).pc + 4) g ∧ (proj u).sp = (proj s).sp

end
end CertiFFI.Card.Rules.Release.Export.CallRule
