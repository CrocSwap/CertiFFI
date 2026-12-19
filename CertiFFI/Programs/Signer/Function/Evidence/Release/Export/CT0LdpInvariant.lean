/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0Walk
public import CertiFFI.Card.Rules.Release.Export.CT0AluCardDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- The closure facts of the card's part `J` of an `LDP` word's start label: `Debug.Off`,
`Debug.UserCtx`, the walk base, the view frame and the `SEE` frame. -/
abbrev LdpCoreInv (r₀ : Regs) (J : State → Prop) : Prop :=
  (∀ s, J s → Debug.Off s) ∧ (∀ s, J s → Debug.UserCtx s) ∧
  (∀ s, J s → WalkNonPubEq r₀ s.regs) ∧
  (∀ s t, t.regs = s.regs → CT0AluCard.ViewKeep s t → J s → J t) ∧
  (∀ (v : Int) s, J s → J { s with regs := Register.SEE.set v s.regs })

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
