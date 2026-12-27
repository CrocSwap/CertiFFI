/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Runtime.Defs.CalledWitness

/-!
# A joint witness for the called heap premise

A finite execution with two decoded BLs, one allocation and one free. A private
byte records ownership of the fresh block. An independent argument stays live.
This exercises the generic contract, without asserting a specific deployment.
-/
open IsaWitness.Std.UserView.Abi (Preserved SpAligned)
@[expose] public section
namespace CertiFFI.Card.Runtime.CalledWitness
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Std.Cycle.Call
open CertiFFI.Card.Rules.Release.Export.CallRule
set_option autoImplicit false

open St

private theorem bounds {p n : Nat} (hp : p + n < 1024) {a : VA}
    (h : InBlock (BitVec.ofNat 64 p, n) a) : p ≤ a.toNat ∧ a.toNat < p + n := by
  obtain ⟨j, hj, rfl⟩ := h
  change j < n at hj
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem objBounds {a : VA} (h : InBlock obj a) : 256 ≤ a.toNat ∧ a.toNat < 296 :=
  bounds (p := 256) (n := 40) (by decide) h
private theorem argBounds {a : VA} (h : InBlock arg a) : 512 ≤ a.toNat ∧ a.toNat < 584 :=
  bounds (p := 512) (n := 72) (by decide) h

private theorem disjoint : BlocksDisjoint obj arg := by
  intro a ho ha
  have := objBounds ho
  have := argBounds ha
  omega

theorem sound : model.Sound layout kw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v a h
    have ha : a = 16 ∨ InBlock obj a ∨ InBlock arg a := by
      rcases h with h | h | ⟨_, h⟩
      · exact .inr h
      · exact .inl h
      · exact .inr (.inl h)
    simp only [layout, kw, not_false_eq_true, and_true]
    rcases ha with rfl | h | h
    · decide
    · have := objBounds h
      omega
    · have := argBounds h
      omega
  · intro v h rep b hb a ha
    change h = if v.mem 16 = some 1 then during else before at rep
    subst h
    split at hb <;> rename_i hm
    · simp [during] at hb
      rcases hb with rfl | rfl
      · have := objBounds ha
        exact ⟨.inl ha, fun h => h.elim (by intro e; subst a; simp at * <;> omega) (fun p => p.1 hm)⟩
      · have := argBounds ha
        exact ⟨.inr ha, fun h => h.elim (by intro e; subst a; simp at * <;> omega) (fun p => p.1 hm)⟩
    · simp [before] at hb
      subst b
      have := argBounds ha
      exact ⟨.inr ha, fun h => h.elim (by intro e; subst a; simp at * <;> omega) (fun p => disjoint a p.2 ha)⟩
  · intro v h rep
    change h = if v.mem 16 = some 1 then during else before at rep
    subst h
    split <;> simp [before, during, disjoint]
  · intro v w h rep _ frame
    change h = if w.mem 16 = some 1 then during else before
    rw [(frame 16 (.inl rfl)).1]
    exact rep

private theorem preserved (p x l q y k : VA) (b c : Bool) :
    Preserved (view p x l b).toView (view q y k c).toView := by
  refine ⟨?_, rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩
  intro i lo hi
  simp [view, show i ≠ 0 by omega, show i.val ≠ 30 by omega]

private theorem allocFacts : ReturnFactsW proj content kw allocC enterA before retA := by
  refine ⟨during, ⟨rfl, ?_, rfl, rfl, rfl⟩, preserved .., rfl, ?_,
    fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · intro a ha
    have := objBounds ha
    refine ⟨.inr ⟨by decide +kernel, ha⟩, rfl, rfl, .inl ha, ?_⟩
    exact fun h => h.elim (by intro e; subst a; simp at * <;> omega) (fun p => p.1 rfl)
  · intro a outside
    have h : a ≠ 16 := fun e => outside (.inl (.inl e))
    change mem true a = mem false a
    unfold mem
    rw [ite_eq_right h, ite_eq_right h]

private theorem freeFacts : ReturnFactsW proj content kw freeC enterF during retF := by
  refine ⟨before, ⟨rfl, rfl⟩, preserved .., rfl, ?_, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  intro a outside
  have h : a ≠ 16 := fun e => outside (.inl (.inr (.inl e)))
  change mem false a = mem true a
  unfold mem
  rw [ite_eq_right h, ite_eq_right h]

private theorem first {s t z : St} {ret : VA} {n : Nat}
    (only : ∀ u, Step s u → u = z) (back : ReturnedW proj s z ret)
    (pos : 0 < n) (run : RunUntil Step (CallStopW proj terminal s ret) n s t) : t = z := by
  cases run with
  | zero => omega
  | @succ m _ u _ edge guard tail =>
    have := only u edge
    subst u
    have hz : m = 0 := by
      apply Classical.byContradiction
      intro h
      exact guard h (.inl back)
    subst m
    cases tail
    rfl

theorem allocSafe : CalledSafeW Step proj content kw resv terminal reach 72 allocC := by
  intro s u g _ _ edge _ entry _ n t pos run
  have pc := entry.1
  cases edge <;> try exact absurd pc (by decide +kernel)
  have hg : g = before := entry.2.2.2.2.2.2.2.2
  have ht := first (s := enterA) (ret := (proj callA).pc + 4) (z := retA)
    (fun v hv => by cases hv; rfl) ⟨rfl, rfl⟩ pos run
  subst g t
  exact .inr (.inr allocFacts)

theorem freeSafe : CalledSafeW Step proj content kw resv terminal reach 136 freeC := by
  intro s u g _ _ edge _ entry _ n t pos run
  have pc := entry.1
  cases edge <;> try exact absurd pc (by decide +kernel)
  have hg : g = during := entry.2.2.2.2.2.2
  have ht := first (s := enterF) (ret := (proj callF).pc + 4) (z := retF)
    (fun v hv => by cases hv; rfl) ⟨rfl, rfl⟩ pos run
  subst g t
  exact .inr (.inr freeFacts)

theorem joint :
    CalledHeapPremise Step proj content kw resv terminal reach layout 72 136 40 8192 entries ∧
    (entries start [arg] ∧ model.Rep (proj start) before ∧ arg ∈ before.live) ∧
    Fires callA enterA retA 72 allocC before ∧ Fires callF enterF retF 136 freeC during ∧
    model.Rep (proj retF) before := by
  refine ⟨⟨model, sound, allocSafe, freeSafe, ?_⟩, ⟨⟨rfl, rfl⟩, rfl, .head _⟩, ?_, ?_, rfl⟩
  · rintro s bs ⟨rfl, rfl⟩
    exact ⟨before, rfl, fun _ h => .inl h⟩
  · exact ⟨⟨1, .succ .setup (.zero _)⟩, rfl, .blA, rfl,
      ⟨rfl, rfl, by unfold SpAligned; decide +kernel, by unfold resv; decide +kernel,
        rfl, by decide, rfl, by decide, rfl⟩,
      by decide +kernel, .succ .alloc (fun h => absurd rfl h) (.zero _),
      fun h => h, rfl, rfl⟩
  · exact ⟨⟨4, .succ .setup (.succ .blA (.succ .alloc (.succ .prepare (.zero _))))⟩,
      rfl, .blF, rfl, ⟨rfl, rfl, by unfold SpAligned; decide +kernel, by unfold resv; decide +kernel,
        ⟨40, .head _⟩, rfl, rfl⟩, by decide +kernel,
      .succ .free (fun h => absurd rfl h) (.zero _), fun h => h, rfl, rfl⟩

end CertiFFI.Card.Runtime.CalledWitness
end
