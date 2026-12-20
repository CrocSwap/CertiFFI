/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Actual
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Witness
import CertiFFI.Card.WitnessType

/-! D2775 exercise for CT0: the witness type of `ct0Contract` is inhabited by the X pair with
differing secrets (`ct0Witness`), so the contract is not vacuous on its guard. -/

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
set_option autoImplicit false
set_option maxRecDepth 40000

theorem ct0EntryExercise : phasec_witness_type% ct0Contract [] [] := by
  obtain ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, X, -⟩ := ct0Witness
  exact ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, True.intro, X, ct0Contract X⟩

/-- Claim-review exercise on the model run (review LOW-1): on the witness pair, the nested (a)
guard and conclusion are inhabited. Entry 1 has a first-return run, and entry 2 has a partner of
the same length with the same erased observations and low-equal results. -/
theorem ct0ModelExercise : ∃ r k₁ k₂ s₁ s₂ e₁ e₂, CT0X r k₁ k₂ s₁ s₂ e₁ e₂ ∧ e₁.a ≠ e₂.a ∧
    ∃ xs₁ t₁ xs₂ t₂, UserFirst r.main k₁ s₁ e₁.ret xs₁ t₁ ∧ xs₁.length ≤ 35 ∧
      UserFirst r.main k₂ s₂ e₂.ret xs₂ t₂ ∧ xs₂.length = xs₁.length ∧
      IsaWitness.Std.TwoRun.SameObs IsaWitness.Std.Leak.eraseValue s₁ t₁ s₂ t₂ ∧
      IsaWitness.Std.TwoRun.Low (ct0Lab (limbSec e₁.pa e₁.pb s₁) 35) t₁ t₂ := by
  obtain ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, X, differ⟩ := ct0Witness
  have res := ct0Contract X
  obtain ⟨xs₁, t₁, first₁, len₁⟩ := res.uninterrupted.1
  obtain ⟨xs₂, t₂, first₂, len₂, obs, low⟩ := res.uninterrupted.2 xs₁ t₁ first₁
  exact ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, X, differ, xs₁, t₁, xs₂, t₂, first₁, len₁, first₂, len₂,
    obs, low⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
