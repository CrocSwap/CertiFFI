/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! The list of a header in which a way looks for its calls (`Header.fars`): the assumed functions and, beside an allocator, the exits.
  `Header.fars_get`     an assumed function stands in it at its own number
  `Header.fars_called`  an entry with a place is an assumed function: no call to an exit comes back
  `Header.fars_inside`  where a way stops doesn't depend on the library's memory -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open IsaWitness.Std OSWitness.Machine
set_option autoImplicit false

/-- Without an allocator the list is that of the assumed functions. -/
theorem Header.fars_quiet {H : Header} (quiet : H.allocates = false) (base : BitVec 64) (own : Own) (s : State) : H.fars base own s = H.assumed.map (Assumption.far base own s) := by
  unfold Header.fars
  rw [quiet]

theorem Header.fars_get {H : Header} {base : BitVec 64} {own : Own} {s : State} {k : Nat} {a : Assumption} (get : H.assumed[k]? = some a) :
    (H.fars base own s)[k]? = some (Assumption.far base own s a) := by
  have named : (H.assumed.map (Assumption.far base own s))[k]? = some (Assumption.far base own s a) := by
    rw [List.getElem?_map, get]
    rfl
  unfold Header.fars
  split
  · exact named
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp named).1]
    exact named

theorem Header.fars_called {H : Header} {base pc : BitVec 64} {own : Own} {s : State} {k : Nat} {f : Far} {how : How} (hit : (H.fars base own s)[k]? = some f) (place : pc ∈ f.places how) :
    ∃ a, H.assumed[k]? = some a ∧ f = Assumption.far base own s a := by
  have named (get : (H.assumed.map (Assumption.far base own s))[k]? = some f) : ∃ a, H.assumed[k]? = some a ∧ f = Assumption.far base own s a := by
    rw [List.getElem?_map] at get
    obtain ⟨a, at_, same⟩ := Option.map_eq_some_iff.mp get
    exact ⟨a, at_, same.symm⟩
  unfold Header.fars at hit
  split at hit
  · exact named hit
  · rw [List.getElem?_append] at hit
    split at hit
    · exact named hit
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hit)
      cases place

theorem Header.fars_inside (H : Header) (base : BitVec 64) (own own' : Own) (s : State) : Inside (H.fars base own s) = Inside (H.fars base own' s) := by
  have same : H.fars base own s = (H.fars base own' s).map fun f => { f with own := own } := by
    unfold Header.fars
    split
    · rw [List.map_map]
      rfl
    · rw [List.map_append, List.map_map, List.map_map]
      rfl
  funext x
  rw [same]
  unfold Inside
  rw [List.any_map]
  refine congrArg (And _) (propext ⟨?_, ?_⟩)
  · rintro ⟨f, m, e⟩
    obtain ⟨g, there, rfl⟩ := List.mem_map.mp m
    exact ⟨g, there, e⟩
  · rintro ⟨g, m, e⟩
    exact ⟨_, List.mem_map.mpr ⟨g, m, rfl⟩, e⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
