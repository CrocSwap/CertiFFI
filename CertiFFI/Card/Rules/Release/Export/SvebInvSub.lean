/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
/-!
# SvebInvSub: inventory monotonicity of the classifier and of `FormAvoidsOkPL`

`classify` and `classifyAbove` pick the form by the word alone (`classifyForm`,
`classifyFormAbove`) and then look its witness up in the inventory. So a decode at an inventory
`inv` whose witnesses are all witnesses of `inv'` is a decode at `inv'` with the same form and
witness (`classify_sub`, `classifyAbove_sub`), and `FormAvoidsOkPL` at `inv'` gives it at `inv`
(`formAvoidsOkPL_sub`). Used by the example card to run at `fullInventory` without the LS64
forms (LS64 route B, sve-b) while keeping its per-word avoid facts decided at `fullInventory`.
-/
@[expose] public section
open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Rules.Release.Export.SvebInvSub
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model

/-- A decode at a sub-inventory is a decode at the larger one, with the same form and witness. -/
theorem classify_sub {inv inv' : InventoryWitnesses}
    (hsub : ∀ f W, inv f = some W → inv' f = some W) {w : BitVec 32} {d : DecodedForm inv}
    (h : classify inv w = some d) :
    ∃ d' : DecodedForm inv', classify inv' w = some d' ∧ d'.form = d.form ∧
      HEq d'.witness d.witness := by
  unfold classify at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · rename_i W hW
      split at h
      · rename_i hm
        cases h
        refine ⟨⟨f, W, hsub f W hW, Classical.choose (W.spec.encode_onto w hm.1 hm.2)⟩, ?_,
          rfl, HEq.rfl⟩
        unfold classify
        split
        · rename_i hn; rw [hf] at hn; cases hn
        · rename_i f2 hf2
          rw [hf] at hf2; cases hf2
          split
          · rename_i hn; rw [hsub f W hW] at hn; cases hn
          · rename_i W2 hW2
            have e := (hsub f W hW).symm.trans hW2
            cases e
            rw [dite_eq_left_of_eq_true (eq_true hm)]
      · cases h

/-- `classify_sub` for the re-decode above a `SEE` index. -/
theorem classifyAbove_sub {inv inv' : InventoryWitnesses}
    (hsub : ∀ f W, inv f = some W → inv' f = some W) {see : Int} {w : BitVec 32}
    {d : DecodedForm inv} (h : classifyAbove inv see w = some d) :
    ∃ d' : DecodedForm inv', classifyAbove inv' see w = some d' ∧ d'.form = d.form ∧
      HEq d'.witness d.witness := by
  unfold classifyAbove at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · rename_i W hW
      split at h
      · rename_i hm
        cases h
        refine ⟨⟨f, W, hsub f W hW, Classical.choose (W.spec.encode_onto w hm.1 hm.2)⟩, ?_,
          rfl, HEq.rfl⟩
        unfold classifyAbove
        split
        · rename_i hn; rw [hf] at hn; cases hn
        · rename_i f2 hf2
          rw [hf] at hf2; cases hf2
          split
          · rename_i hn; rw [hsub f W hW] at hn; cases hn
          · rename_i W2 hW2
            have e := (hsub f W hW).symm.trans hW2
            cases e
            rw [dite_eq_left_of_eq_true (eq_true hm)]
      · cases h

/-- **`FormAvoidsOkPL` passes to a sub-inventory**: every decode at `inv` is one at `inv'` with
the same witness, so the per-case writes and per-call frames are the same. -/
theorem formAvoidsOkPL_sub {S : ∀ {α : Type}, State → Call α → Prop} {P : State → Prop}
    {inv inv' : InventoryWitnesses} (hsub : ∀ f W, inv f = some W → inv' f = some W)
    {ls : List Loc} {w : BitVec 32} (h : FormAvoidsOkPL S P inv' ls w) :
    FormAvoidsOkPL S P inv ls w := by
  intro d hd
  obtain ⟨d', hd', hf, hw⟩ : ∃ d' : DecodedForm inv',
      (classify inv' w = some d' ∨ ∃ see, classifyAbove inv' see w = some d') ∧
        d'.form = d.form ∧ HEq d'.witness d.witness := by
    rcases hd with hd | ⟨see, hd⟩
    · obtain ⟨d', h1, h2, h3⟩ := classify_sub hsub hd
      exact ⟨d', .inl h1, h2, h3⟩
    · obtain ⟨d', h1, h2, h3⟩ := classifyAbove_sub hsub hd
      exact ⟨d', .inr ⟨see, h1⟩, h2, h3⟩
  have H := h d' hd'
  obtain ⟨f, W, _, _⟩ := d
  obtain ⟨f', W', _, _⟩ := d'
  dsimp only at hf hw H ⊢
  subst hf
  cases eq_of_heq hw
  exact H

end CertiFFI.Card.Rules.Release.Export.SvebInvSub
