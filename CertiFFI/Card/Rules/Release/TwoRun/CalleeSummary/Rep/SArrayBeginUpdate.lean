/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayBeginUpdateDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayCommitRaw
/-!
# `CalleeSummary.Rep.SArrayBeginUpdate`

Ported from lean-runtime cfc6ef4c `Representation/SArray/BeginUpdate.lean` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

theorem Heap.begin_update (heap : Heap α) (state : Mach) (old : heap.Related state)
    (target : Cell α) (rest : List (Cell α)) (cells : heap.cells = target :: rest)
    (exclusive : target.Exclusive heap.geometry.roots) (size : Nat)
        (fits : size ≤ target.spec.capacity)
    (owner : Root) (tail : List Root) (roots : heap.geometry.roots = owner :: tail)
    (owned : owner.mode = .owned) (reference : owner.value = .object target.id) :
    (heap.beginUpdate target rest size owner tail).Related state := by
  have targetMember : target ∈ heap.cells := by rw [cells]; exact List.mem_cons_self
  have restMember : ∀ cell, cell ∈ rest → cell ∈ heap.cells := by
    intro cell member; rw [cells]; exact List.mem_cons_of_mem _ member
  have ownerMember : owner ∈ heap.geometry.roots := by rw [roots]; exact List.mem_cons_self
  have tailMember : ∀ root, root ∈ tail → root ∈ heap.geometry.roots := by
    intro root member; rw [roots]; exact List.mem_cons_of_mem _ member
  have prior := old.cells target targetMember
  obtain ⟨⟨value, live⟩, unique, noBorrows⟩ := exclusive
  have counts := prior.counts
  simp only [Cell.CountsRelated, live] at counts
  have source : ∀ mode,
      credits heap.geometry.roots mode target.id = if mode = .owned then 1 else 0 := by
    intro mode
    cases mode with
    | owned => exact unique
    | borrowed => exact noBorrows
    | storage => exact counts.2.2.2.1
    | disposal => exact counts.2.2.2.2
  have tailZero : ∀ mode, credits tail mode target.id = 0 := by
    intro mode
    have equation := credits_cons owner tail mode target.id
    rw [owned, reference, ← roots, source] at equation
    cases mode <;> simp at equation <;> omega
  have newCredits : ∀ mode, credits
      ({owner with mode := .storage} :: tail) mode target.id = if mode = .storage then 1 else 0 :=
          by
    intro mode
    rw [credits_cons]
    cases mode <;> simp [reference, tailZero]
  have ids : (heap.cells.map Cell.id).Nodup := by
    have h := old.footprint.objectIds
    rw [old.footprintCells, List.map_map] at h
    exact h
  have newIds : (({owner with mode := .storage} :: tail).map Root.id).Nodup := by
    simpa only [roots, List.map_cons] using old.footprint.rootIds
  have newLocations : (({owner with mode := .storage} :: tail).map Root.location).Nodup := by
    simpa only [roots, List.map_cons] using old.footprint.rootLocations
  refine {
    footprintCells := ?_
    footprint := old.footprint.restrict_roots heap.geometry state _ newIds newLocations ?_
    cells := ?_
    roots := ?_
    unpagedPersistent := ?_}
  · change heap.geometry.cells =
      ({target with phase := .raw, size := size} :: rest).map Cell.footprint
    rw [old.footprintCells, cells]
    rfl
  · intro root member
    rcases List.mem_cons.mp member with equal | member
    · subst root
      exact ⟨owner, ownerMember, rfl, rfl⟩
    · exact ⟨root, tailMember root member, rfl, rfl⟩
  · intro cell member
    change cell ∈ {target with phase := .raw, size := size} :: rest at member
    rcases List.mem_cons.mp member with equal | member
    · subst cell
      exact ⟨prior.wellFormed, prior.nonScalar, trivial, ⟨fits, trivial⟩, trivial,
        by change _; simp [Cell.CountsRelated, Heap.beginUpdate, newCredits]⟩
    · have previous := old.cells cell (restMember cell member)
      have different : cell.id ≠ target.id := by
        have unique := ids
        rw [cells, List.map_cons] at unique
        intro same
        exact (List.nodup_cons.mp unique).1 (List.mem_map.mpr ⟨cell, member, same⟩)
      have credit : ∀ mode, credits
          (heap.beginUpdate target rest size owner tail).geometry.roots mode cell.id =
          credits heap.geometry.roots mode cell.id := by
        intro mode
        rw [roots]
        exact credits_retag_other owner tail target.id cell.id reference different .storage mode
      refine {previous with counts := ?_}
      simpa only [Cell.CountsRelated, credit] using previous.counts
  · intro root member
    change root ∈ {owner with mode := .storage} :: tail at member
    rcases List.mem_cons.mp member with equal | member
    · subst root
      have realized := old.roots owner ownerMember
      simp only [RootRelated, reference] at realized ⊢
      obtain ⟨cell, cellMember, sameId, pointer, _⟩ := realized
      have same := eq_of_nodup_keys Cell.id heap.cells ids cell target cellMember targetMember
          sameId
      subst cell
      exact ⟨{target with phase := .raw, size := size}, List.mem_cons_self, rfl, pointer, rfl⟩
    · have realized := old.roots root (tailMember root member)
      unfold RootRelated at realized ⊢
      cases rootValue : root.value with
      | scalar scalar => simpa only [rootValue] using realized
      | object id =>
          rw [rootValue] at realized
          obtain ⟨cell, cellMember, sameId, pointer, mode⟩ := realized
          rw [cells] at cellMember
          rcases List.mem_cons.mp cellMember with equal | cellMember
          · subst cell
            have positive := credits_pos_of_member tail root member root.mode target.id rfl
              (rootValue.trans (congrArg Value.object sameId.symm))
            rw [tailZero] at positive
            omega
          · exact ⟨cell, List.mem_cons_of_mem _ cellMember, sameId, pointer, mode⟩
  · intro cell member unpaged
    change cell ∈ {target with phase := .raw, size := size} :: rest at member
    rcases List.mem_cons.mp member with equal | member
    · subst cell
      obtain ⟨v, persistent⟩ := old.unpagedPersistent target targetMember unpaged
      rw [live] at persistent
      cases persistent
    · exact old.unpagedPersistent cell (restMember cell member) unpaged

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
