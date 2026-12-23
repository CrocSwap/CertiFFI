/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Memory
public import CertiFFI.Card.Rules.Release.Export.BranchOk
public import CertiFFI.Card.Rules.Release.Export.SvebLeafFlags
public import CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
/-!
# Pages stay not guarded during a run

A cycle changes only the access and dirty flags of a page descriptor, so a page that is not guarded
at entry is not guarded later. A program that jumps through a register uses this at its target.
-/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

private theorem result_of_guarded {r : Result} {g : Bool} (h : okGuarded r = some g) :
    (okResult r).isSome := by
  unfold okGuarded at h
  split at h
  · rename_i e
    unfold okResult
    rw [e]
    rfl
  · cases h

private theorem guarded_of_result {r : Result} (h : (okResult r).isSome) :
    ∃ g, okGuarded r = some g := by
  unfold okResult at h
  split at h
  · rename_i e
    unfold okGuarded
    rw [e]
    exact ⟨_, rfl⟩
  · cases h

theorem unguarded_of_taken {s t : State} (step : TakenInv s t)
    (cfg : ∀ x, cfgAt t x = cfgAt s x) {q : BitVec 64}
    (h : el0FetchGuarded? s q = some false) : el0FetchGuarded? t q = some false := by
  unfold el0FetchGuarded? at h ⊢
  rw [cfg]
  cases hc : cfgAt s q with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    have ok : (okResult (translate c (memOf t) fetchAccess q)).isSome := SvebCycleTaken.fetch_ok_step c (memOf s) (memOf t) q
      (fun y hy => step.2.2.1 q c _ hc y hy) (result_of_guarded h)
    obtain ⟨g, hg⟩ := guarded_of_result ok
    obtain ⟨l, a, d', p, leaf, bit⟩ := okGuarded_leaf c (memOf t) fetchAccess q g hg
    obtain ⟨d, leaf₀, same⟩ := SvebLeafFlags.leaf_step c (memOf s) (memOf t) fetchAccess q
      (fun y hy => step.2.2.1 q c _ hc y hy) l a d' p leaf
    obtain ⟨l₀, a₀, d₀, p₀, old, bit₀⟩ := okGuarded_leaf c (memOf s) fetchAccess q false h
    rw [leaf₀] at old
    cases old
    rw [hg, ← bit]
    have e := same.1 50 (by decide) (by decide)
    simp only [BitVec.testBit_toNat] at e
    rw [e, bit₀]

theorem Walks.unguarded {s t : State} (p : Walks s t) {q : BitVec 64}
    (h : el0FetchGuarded? s q = some false) : el0FetchGuarded? t q = some false := by
  induction p with
  | refl => exact h
  | snoc _ e ih => exact unguarded_of_taken e.1 e.2 ih

end CertiFFI.Card.Walk
end
