/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
set_option autoImplicit false

/-- One memory hop: `TakenInv` with the configuration kept at every VA. -/
def Hop (s e : State) : Prop := TakenInv s e ∧ ∀ va, cfgAt e va = cfgAt s va

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
