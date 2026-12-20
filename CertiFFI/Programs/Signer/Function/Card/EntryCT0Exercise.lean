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

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
