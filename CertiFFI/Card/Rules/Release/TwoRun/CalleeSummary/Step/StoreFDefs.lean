/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- Every low VA's EL0 fetch physical address is unchanged from `s` to `t`. -/
def FetchKept (s t : State) : Prop :=
  ∀ x : BitVec 64, x.getLsbD 55 = false → el0FetchPA? t x = el0FetchPA? s x

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
