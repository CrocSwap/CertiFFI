/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Object
/-!
# `CalleeSummary.Rep.RootCredits`

Ported from lean-runtime cfc6ef4c `Representation/RootCredits.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u




theorem credits_pos_of_member (roots : List Root) (root : Root) (member : root ∈ roots)
    (mode : RootMode) (id : ObjectId) (modeEq : root.mode = mode) (valueEq : root.value
        = .object id) :
    0 < credits roots mode id := by
  have present : root ∈ roots.filter (fun root => decide (root.mode = mode ∧ root.value
      = .object id)) := by
    apply List.mem_filter.mpr
    exact ⟨member, by simp only [modeEq, valueEq, and_self, decide_true]⟩
  unfold credits
  exact List.length_pos_iff.mpr (fun empty => by rw [empty] at present; cases present)

theorem credits_retag_other (owner : Root) (tail : List Root) (target id : ObjectId)
    (reference : owner.value = .object target) (different : id ≠ target)
    (newMode mode : RootMode) :
    credits ({owner with mode := newMode} :: tail) mode id = credits (owner :: tail) mode id := by
  have noValue : Value.object target ≠ .object id := fun h => different (Value.object.inj h).symm
  simp only [credits_cons, reference]
  simp only [noValue, and_false, ite_false, Nat.zero_add]


end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
