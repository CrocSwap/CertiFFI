/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryResult
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Joint
import CertiFFI.Card.WitnessType

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false
set_option maxRecDepth 40000

theorem comparatorEntryExercise : phasec_witness_type% comparatorResult [] [] := by
  obtain ⟨r, e, k, s, entry, access, _⟩ := comparatorJoint
  exact ⟨r, k, s, e, True.intro, entry, access, comparatorResult r k s e entry access⟩

theorem canonicalEntryExercise : phasec_witness_type% canonicalResult [] [] := by
  obtain ⟨r, e, k, s, entry, access, _⟩ := canonicalJoint
  exact ⟨r, k, s, e, True.intro, entry, access, canonicalResult r k s e entry access⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
