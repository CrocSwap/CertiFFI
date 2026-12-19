/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycle

/-! # `Release.TwoRun.PubFilter`: GPR-only filters of `cyclePubE` (D2122 E-pub)

A card's per-step public set is `cyclePubE` plus `InGuardedPage` with some general-purpose registers
removed. `cyclePubOK_filterE`: every such filter meets the instruction step's per-location
premises (`CyclePubOK`). -/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
namespace CertiFFI.Card.Rules.Release.TwoRun.PubFilter
open IsaWitness.Release.TwoRun
set_option autoImplicit false

theorem nongpr_req :
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.endReads, ∀ i, l ≠ Loc.gpr i) ∧
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.ssReads, ∀ i, l ≠ Loc.gpr i) := by
  decide

/-- E-pub: a filter that drops only general-purpose registers keeps `CyclePubOK`. -/
theorem cyclePubOK_filterE (kp : Loc → Bool) (hk : ∀ l, kp l = false → ∃ i, l = .gpr i) :
    CyclePubOK ((cyclePubE ++ [Loc.bBool .InGuardedPage]).filter kp) := by
  have E := cyclePubOK_cyclePubE
  have src : ∀ {l}, l ∈ (cyclePubE ++ [Loc.bBool .InGuardedPage]).filter kp →
      l ∈ cyclePubE ∨ l = Loc.bBool .InGuardedPage := by
    intro l hl
    have := (List.mem_filter.mp hl).1
    simpa using this
  have kp' : ∀ {l}, l ∈ cyclePubE → (∀ i, l ≠ .gpr i) →
      l ∈ (cyclePubE ++ [Loc.bBool .InGuardedPage]).filter kp := fun {l} hl hn =>
    List.mem_filter.mpr ⟨List.mem_append_left _ hl, by
      cases h : kp l with
      | true => rfl
      | false => obtain ⟨i, rfl⟩ := hk l h; exact absurd rfl (hn i)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; rcases src hl with h | rfl
    · exact E.no l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpA l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.amb l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.cond l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.rest l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.vlow l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpE l h
    · decide
  · exact kp' E.pc (by intro i h; cases h)
  · intro l hl; exact kp' (E.reads l hl) (nongpr_req.1 l hl)
  · intro l hl; exact kp' (E.en l hl) (nongpr_req.2 l hl)
  · exact kp' E.ss (by intro i h; cases h)

end CertiFFI.Card.Rules.Release.TwoRun.PubFilter
