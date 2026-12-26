/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinWalk

/-! What the only answer of a translation looks like if it has a mark or attributes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinShape
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

variable {r : IsaWitness.Std.Translate.Result} {p : Nat} {a : Attrs} {n g : Bool} {u : Option LeafUpdate}

theorem guarded_of (h : r.alts = [⟨.ok p a n g, u⟩]) : okGuarded r = some g := by
  obtain ⟨reads, leaf, alts, res⟩ := r
  change alts = _ at h
  subst h
  rfl

theorem guarded_inv (h : okGuarded r = some g) : ∃ p a n u, r.alts = [⟨.ok p a n g, u⟩] := by
  obtain ⟨reads, leaf, alts, res⟩ := r
  rcases alts with _ | ⟨⟨o, u⟩, _ | ⟨b, l⟩⟩
  · have h : (none : Option Bool) = some g := h
    cases h
  · cases o with
    | fault k l =>
      have h : (none : Option Bool) = some g := h
      cases h
    | ok p a n g' =>
      have h : some g' = some g := h
      cases h
      exact ⟨p, a, n, u, rfl⟩
  · cases o with
    | fault k l' =>
      have h : (none : Option Bool) = some g := h
      cases h
    | ok p a n g' =>
      have h : (none : Option Bool) = some g := h
      cases h

theorem attrs_inv (h : UserTranslation.okAttrs r = some (p, a)) : ∃ n g u, r.alts = [⟨.ok p a n g, u⟩] := by
  obtain ⟨reads, leaf, alts, res⟩ := r
  rcases alts with _ | ⟨⟨o, u⟩, _ | ⟨b, l⟩⟩
  · have h : (none : Option (Nat × Attrs)) = some (p, a) := h
    cases h
  · cases o with
    | fault k l =>
      have h : (none : Option (Nat × Attrs)) = some (p, a) := h
      cases h
    | ok p' a' n g =>
      have h : some (p', a') = some (p, a) := h
      cases h
      exact ⟨n, g, u, rfl⟩
  · cases o with
    | fault k l' =>
      have h : (none : Option (Nat × Attrs)) = some (p, a) := h
      cases h
    | ok p' a' n g =>
      have h : (none : Option (Nat × Attrs)) = some (p, a) := h
      cases h

end CertiFFI.Card.Entry.Interrupted.TwinShape
end
