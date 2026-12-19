/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- Any two `step`s from `SLow S` states have the same erased events and end `SLow S'`. -/
@[expose] def StepPair (er : Event → Event) (step : State → State → Prop) (S S' : SLab) : Prop :=
  ∀ s s' t t', SLow S s s' → step s t → step s' t' → SameObs er s t s' t' ∧ SLow S' t t'

end CertiFFI.Card.Rules.Release.TwoRun
