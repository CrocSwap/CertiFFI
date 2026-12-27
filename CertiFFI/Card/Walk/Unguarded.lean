/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Memory
public import CertiFFI.Card.Rules.Release.Export.BranchOk
public import IsaWitness.Release.Export.SvebLeafFlags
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

/-- The successful guarded view names its one alternative. The proof goes by the shape of the
result, so it needs no fact about how `okGuarded` matches. -/
private theorem guarded_alt (r : Result) (g : Bool) (h : okGuarded r = some g) :
    ∃ pa attrs ng u, r.alts = [{ outcome := .ok pa attrs ng g, update := u }] := by
  obtain ⟨reads, leaf, alts, rest⟩ := r
  rcases alts with _ | ⟨⟨o, u⟩, _ | ⟨y, ys⟩⟩
  · exact nomatch (show (none : Option Bool) = some g from h)
  · cases o with
    | ok pa attrs ng gp =>
      have e : gp = g := Option.some.inj (show some gp = some g from h)
      subst e
      exact ⟨pa, attrs, ng, u, rfl⟩
    | _ => exact nomatch (show (none : Option Bool) = some g from h)
  · cases o <;> exact nomatch (show (none : Option Bool) = some g from h)

private theorem result_of_guarded {r : Result} {g : Bool} (h : okGuarded r = some g) :
    (okResult r).isSome := by
  obtain ⟨pa, attrs, ng, u, e⟩ := guarded_alt r g h
  unfold okResult
  rw [e]
  rfl

private theorem guarded_of_result {r : Result} (h : (okResult r).isSome) :
    ∃ g, okGuarded r = some g := by
  obtain ⟨reads, leaf, alts, rest⟩ := r
  rcases alts with _ | ⟨⟨o, u⟩, _ | ⟨y, ys⟩⟩
  · exact nomatch (show false = true from h)
  · cases o with
    | ok pa attrs ng gp => exact ⟨gp, rfl⟩
    | _ => exact nomatch (show false = true from h)
  · cases o <;> exact nomatch (show false = true from h)

/-- The guarded bit of a successful translation is bit 50 of the leaf descriptor. -/
private theorem alt_gp (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64) :
    ∀ x ∈ (translate c m a va).alts, ∀ pa attrs ng gp, x.outcome = .ok pa attrs ng gp →
      ∃ l ad d t, (translate c m a va).leaf = some (l, ad, d, t) ∧ d.getLsbD 50 = gp := by
  intro x hx pa attrs ng gp hxo
  unfold translate at hx ⊢
  split at hx
  · simp at hx; subst hx; cases hxo
  · rename_i hn
    simp only [hn] at ⊢
    revert hx
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = p
    obtain ⟨reads, w⟩ := p
    cases w with
    | error e => obtain ⟨k, l⟩ := e; intro hx; simp at hx; subst hx; cases hxo
    | ok v =>
      obtain ⟨l, ad, d, t⟩ := v
      intro hx
      refine ⟨l, ad, d, t, rfl, ?_⟩
      simp only at hx
      repeat' (split at hx)
      all_goals
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
      all_goals repeat' (obtain hx | hx := hx)
      all_goals (try subst hx)
      all_goals (first | cases hxo
                       | (simp only [Outcome.ok.injEq] at hxo; obtain ⟨-, -, -, rfl⟩ := hxo))
      all_goals exact (BitVec.testBit_toNat d).symm

private theorem guarded_leaf (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64) (g : Bool)
    (h : okGuarded (translate c m a va) = some g) :
    ∃ l ad d t, (translate c m a va).leaf = some (l, ad, d, t) ∧ d.getLsbD 50 = g := by
  obtain ⟨pa, attrs, ng, u, e⟩ := guarded_alt _ g h
  exact alt_gp c m a va _ (by rw [e]; exact List.mem_singleton_self _) pa attrs ng g rfl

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
    obtain ⟨l, a, d', p, leaf, bit⟩ := guarded_leaf c (memOf t) fetchAccess q g hg
    obtain ⟨d, leaf₀, same⟩ := IsaWitness.Release.Export.SvebLeafFlags.leaf_step c (memOf s) (memOf t) fetchAccess q
      (fun y hy => step.2.2.1 q c _ hc y hy) l a d' p leaf
    obtain ⟨l₀, a₀, d₀, p₀, old, bit₀⟩ := guarded_leaf c (memOf s) fetchAccess q false h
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
