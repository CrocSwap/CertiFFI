/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- `S` with the fact `P` added to its state invariant. -/
def slabWithP (S : SLab) (P : State → Prop) : SLab := ⟨S.lab, fun s => S.sinv s ∧ P s⟩

end CertiFFI.Card.Rules.Release.TwoRun
