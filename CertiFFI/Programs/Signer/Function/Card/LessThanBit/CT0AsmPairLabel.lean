/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Base.Interface.TwoRun

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmPair
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- `E` with the fact `P` added to its state invariant. -/
def withP (E : SLab) (P : State → Prop) : SLab := ⟨E.lab, fun s => E.sinv s ∧ P s⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmPair
