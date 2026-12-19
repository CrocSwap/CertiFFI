/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeepReadDefs
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeep

/-!
# `Release.TwoRun.ViewKeepRead`: EL0 data-read translations along `ViewKeep`

`readOk_back`: a successful EL0 data-read translation at the later state `t` of a `ViewKeep s t`
change gives one at `s` to the same PA (through the kept `el0ReadPA?` view). So facts stated over
every successful read translation (the PA lies in a set) move from `s` to `t`, also across a
walk's leaf update, where memory changes.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
set_option autoImplicit false

theorem readOk_back {s t : State} (hv : ViewKeep s t) {y : BitVec 64} {c : Cfg} {pa : Nat}
    {u : Option LeafUpdate} (hct : cfgAt t y = some c)
    (hok : okResult (translate c (memOf t) rdAcc y) = some (pa, u)) :
    cfgAt s y = some c ∧ ∃ u', okResult (translate c (memOf s) rdAcc y) = some (pa, u') := by
  have hcs : cfgAt s y = some c := (hv.cfg y).symm.trans hct
  have ht : el0ReadPA? t y = some pa := by simp [el0ReadPA?, hct, hok]
  rw [hv.readPA] at ht
  refine ⟨hcs, ?_⟩
  rcases hk : okResult (translate c (memOf s) rdAcc y) with _ | ⟨p0, u0⟩
  · simp [el0ReadPA?, hcs, hk] at ht
  · refine ⟨u0, ?_⟩
    simp [el0ReadPA?, hcs, hk] at ht
    subst ht
    rfl

/-- A property of every successful EL0 data-read PA of `y` moves along `ViewKeep`. -/
theorem readPAs_keep {s t : State} (hv : ViewKeep s t) {y : BitVec 64} {P : Nat → Prop}
    (h : ∀ c, cfgAt s y = some c → ∀ pa u, okResult (translate c (memOf s) rdAcc y) =
      some (pa, u) → P pa) :
    ∀ c, cfgAt t y = some c → ∀ pa u, okResult (translate c (memOf t) rdAcc y) =
      some (pa, u) → P pa := by
  intro c hct pa u hok
  obtain ⟨hcs, u', hk⟩ := readOk_back hv hct hok
  exact h c hcs pa u' hk

end CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead
