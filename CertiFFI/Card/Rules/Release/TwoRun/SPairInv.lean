/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.SPairInvDefs
public import IsaWitness.Base.Tools.Export.InstructionFacts.STwoRun

/-!
# `Release.TwoRun.SPairInv`: adding a single-run-kept fact to a pairing (D2122 T6)

`SPairM.addInv` (labels `slabWithP`): a fact `P` that every single run of `m` and of `m'`
keeps (from a state in the
start label's `sinv`, on both the `ok` and the `error` outcome) can be added to the start, error
and end labels of an `SPairM`. A card carries facts its fixed per-word labels lack this way
(T6: `NonSecureCycle`). Not a CT0 claim.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

theorem slabWithP_le (S : SLab) (P : State → Prop) : (slabWithP S P).Le S :=
  fun _ _ h => ⟨h.1, h.2.1.1, h.2.2.1⟩

/-- Add a single-run-kept fact to every label of a pairing. -/
theorem SPairM.addInv {er : Event → Event} {ε α β : Type} {S Se S' : SLab} {V : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β} {P : State → Prop}
    (h : SPairM er S Se S' V m m')
    (hok : ∀ s a t, S.sinv s → P s → m s = .ok a t → P t)
    (herr : ∀ s e t, S.sinv s → P s → m s = .error e t → P t)
    (hok' : ∀ s b t, S.sinv s → P s → m' s = .ok b t → P t)
    (herr' : ∀ s e t, S.sinv s → P s → m' s = .error e t → P t) :
    SPairM er (slabWithP S P) (slabWithP Se P) (slabWithP S' P) V m m' := by
  intro s s' hs
  have hr := h s s' ⟨hs.1, hs.2.1.1, hs.2.2.1⟩
  unfold SPairAt at hr ⊢
  revert hr
  cases e1 : m s with
  | ok a t =>
    cases e2 : m' s' with
    | ok b t' =>
      intro ⟨hv, ho, hl⟩
      exact ⟨hv, ho, hl.1, ⟨hl.2.1, hok s a t hs.2.1.1 hs.2.1.2 e1⟩,
        ⟨hl.2.2, hok' s' b t' hs.2.2.1 hs.2.2.2 e2⟩⟩
    | error e t' => intro hr; exact hr.elim
  | error e t =>
    cases e2 : m' s' with
    | ok b t' => intro hr; exact hr.elim
    | error e' t' =>
      intro ⟨he, ho, hl⟩
      exact ⟨he, ho, hl.1, ⟨hl.2.1, herr s e t hs.2.1.1 hs.2.1.2 e1⟩,
        ⟨hl.2.2, herr' s' e' t' hs.2.2.1 hs.2.2.2 e2⟩⟩

end CertiFFI.Card.Rules.Release.TwoRun
