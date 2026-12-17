/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

/-! # `LessThanBit.CT0AsmPair`: re-labelling a word's decode pairing (D2122 T6 assembly)

`spairM_restart`: a decode pairing `S → E` (error label `Se`) restricts to a stronger start label
`D` that is also its error label, when every run from `D` is a normal run (so no error pair arises),
and its end label gains any fact `P` the normal runs from `D` establish. Pairing plumbing over the
exposed `SPairM`/`SLow`; no model reasoning. -/

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.TwoRun
namespace CertiFFI.Generic.Card.LessThanBit.CT0AsmPair
set_option autoImplicit false

/-- `E` with the fact `P` added to its state invariant. -/
def withP (E : SLab) (P : State → Prop) : SLab := ⟨E.lab, fun s => E.sinv s ∧ P s⟩

theorem spairM_restart {er : Event → Event} {S Se E D : SLab} {P : State → Prop}
    {ε : Type} {m : EStateM ε State Unit}
    (h : SPairM er S Se E Eq m m) (hDS : D.Le S)
    (hok : ∀ s, D.sinv s → ∃ t, m s = .ok () t)
    (hkeep : ∀ s t, D.sinv s → m s = .ok () t → P t) :
    SPairM er D D (withP E P) Eq m m := by
  intro s s' hs
  have hr := h s s' (hDS s s' hs)
  obtain ⟨t, ht⟩ := hok s hs.2.1
  obtain ⟨t', ht'⟩ := hok s' hs.2.2
  unfold SPairAt at hr ⊢
  rw [ht, ht'] at hr ⊢
  obtain ⟨hv, ho, hl, e1, e2⟩ := hr
  exact ⟨hv, ho, hl, ⟨e1, hkeep s t hs.2.1 ht⟩, ⟨e2, hkeep s' t' hs.2.2 ht'⟩⟩

/-- `spairM_restart` without an end fact: a decode pairing restarted at a stronger label `D` on
which the action never errs, so its error label may be `D` itself. -/
theorem spairM_restart0 {er : Event → Event} {S Se E D : SLab}
    {ε : Type} {m : EStateM ε State Unit}
    (h : SPairM er S Se E Eq m m) (hDS : D.Le S)
    (hok : ∀ s, D.sinv s → ∃ t, m s = .ok () t) :
    SPairM er D D E Eq m m := by
  intro s s' hs
  have hr := h s s' (hDS s s' hs)
  obtain ⟨t, ht⟩ := hok s hs.2.1
  obtain ⟨t', ht'⟩ := hok s' hs.2.2
  unfold SPairAt at hr ⊢
  rw [ht, ht'] at hr ⊢
  exact hr

end CertiFFI.Generic.Card.LessThanBit.CT0AsmPair
