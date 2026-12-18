/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.CT.WalkEvent
public import CertiFFI.Card.Rules.Release.Interface.CT.Placement

public noncomputable section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.CT
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {l : Layout} {s : State} {es : List Event}

theorem PublicWalk.descriptors (h : PublicWalk l s es)
    (pos : ∀ e ∈ es, PositiveEvent e) : ∀ e ∈ es, descriptorEvent e = true := by
  intro e hit
  rcases pos e hit with small | good
  · cases e <;> try contradiction
    rename_i p n v k tag
    have got : (false, p, n) ∈ memAccesses es :=
      List.mem_filterMap.mpr ⟨_, hit, rfl⟩
    have width := (h false p n got).1
    exact absurd (width.symm.trans small) (by decide)
  · exact good

theorem PublicWalk.covered (h : PublicWalk l s es)
    (pos : ∀ e ∈ es, PositiveEvent e) : Covered es := by
  intro miss
  obtain ⟨e, hit, bad⟩ := List.mem_map.mp miss
  have good := h.descriptors pos e hit
  cases e with
  | memRead _ _ _ k _ | memWrite _ _ _ k _ _ => cases k <;> contradiction
  | _ => contradiction

end CertiFFI.Card.Rules.Release.CT
