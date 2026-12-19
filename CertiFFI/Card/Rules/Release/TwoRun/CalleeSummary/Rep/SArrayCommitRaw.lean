/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayCommitRawDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.FootprintRoots
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.RootCredits
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.HeaderWord
/-!
# `CalleeSummary.Rep.SArrayCommitRaw`

Ported from lean-runtime cfc6ef4c `Representation/SArray/CommitRaw.lean` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
set_option autoImplicit true
universe u
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

/-- Commit actual initialized header/metadata/payload bytes from raw storage.
The unique storage ticket becomes owned, and the complete heap/RC relation is
derived at the same state. Native stores must supply the concrete byte facts. -/
theorem Heap.commit_raw (heap : Heap α) (state : Mach) (old : heap.Related state)
    (target : Cell α) (rest : List (Cell α)) (cells : heap.cells = target :: rest)
        (raw : target.phase = .raw)
    (owner : Root) (tail : List Root) (roots : heap.geometry.roots = owner :: tail)
    (storage : owner.mode = .storage) (reference : owner.value = .object target.id)
    (value : α)
    (header : Header.read target.base state =
      {rc := 1#32, size := 0#16, other := target.headerOther, tag := 248#8})
    (metadata : readLE state.mem (target.base + 8#64) 8 = BitVec.ofNat 64 target.size ∧
      readLE state.mem (target.base + 16#64) 8 = BitVec.ofNat 64 target.spec.capacity)
    (payload : target.spec.payload target.size (target.dataBytes state) value) :
    (heap.commitRaw target rest value owner tail).Related state := by
  have targetMember : target ∈ heap.cells := by rw [cells]; exact List.mem_cons_self
  have restMember : ∀ cell, cell ∈ rest → cell ∈ heap.cells := by
    intro cell member; rw [cells]; exact List.mem_cons_of_mem _ member
  have ownerMember : owner ∈ heap.geometry.roots := by rw [roots]; exact List.mem_cons_self
  have tailMember : ∀ root, root ∈ tail → root ∈ heap.geometry.roots := by
    intro root member; rw [roots]; exact List.mem_cons_of_mem _ member
  have prior := old.cells target targetMember
  have counts := prior.counts
  simp only [Cell.CountsRelated, raw] at counts
  have source : ∀ mode,
      credits heap.geometry.roots mode target.id = if mode = .storage then 1 else 0 := by
    intro mode
    cases mode with
    | owned => exact counts.2.1
    | borrowed => exact counts.2.2.1
    | storage => exact counts.1
    | disposal => exact counts.2.2.2
  have tailZero : ∀ mode, credits tail mode target.id = 0 := by
    intro mode
    have equation := credits_cons owner tail mode target.id
    rw [storage, reference, ← roots, source] at equation
    cases mode <;> simp at equation <;> omega
  have newCredits : ∀ mode, credits
      ({owner with mode := .owned} :: tail) mode target.id = if mode = .owned then 1 else 0 := by
    intro mode
    rw [credits_cons]
    cases mode <;> simp [reference, tailZero]
  have ids : (heap.cells.map Cell.id).Nodup := by
    have h := old.footprint.objectIds
    rw [old.footprintCells, List.map_map] at h
    exact h
  have newIds : (({owner with mode := .owned} :: tail).map Root.id).Nodup := by
    simpa only [roots, List.map_cons] using old.footprint.rootIds
  have newLocations : (({owner with mode := .owned} :: tail).map Root.location).Nodup := by
    simpa only [roots, List.map_cons] using old.footprint.rootLocations
  refine {
    footprintCells := ?_
    footprint := old.footprint.restrict_roots heap.geometry state _ newIds newLocations ?_
    cells := ?_
    roots := ?_
    unpagedPersistent := ?_}
  · change heap.geometry.cells = ({target with phase := .live value} :: rest).map Cell.footprint
    rw [old.footprintCells, cells]
    rfl
  · intro root member
    rcases List.mem_cons.mp member with equal | member
    · subst root
      exact ⟨owner, ownerMember, rfl, rfl⟩
    · exact ⟨root, tailMember root member, rfl, rfl⟩
  · intro cell member
    change cell ∈ {target with phase := .live value} :: rest at member
    rcases List.mem_cons.mp member with equal | member
    · subst cell
      refine ⟨prior.wellFormed, prior.nonScalar, ?_, ⟨prior.metadata.1, metadata⟩, payload, ?_⟩
      · change (Header.read target.base state).size = 0#16 ∧
          (Header.read target.base state).other = target.headerOther
              ∧ (Header.read target.base state).tag = 248#8
        simp only [header]
        trivial
      · change (Header.read target.base state).rc.toNat = credits
          ({owner with mode := .owned} :: tail) .owned target.id ∧ _
        simp [Heap.commitRaw, newCredits, header]
    · have previous := old.cells cell (restMember cell member)
      have different : cell.id ≠ target.id := by
        have unique := ids
        rw [cells, List.map_cons] at unique
        intro same
        exact (List.nodup_cons.mp unique).1 (List.mem_map.mpr ⟨cell, member, same⟩)
      have credit : ∀ mode, credits
          (heap.commitRaw target rest value owner tail).geometry.roots mode cell.id =
          credits heap.geometry.roots mode cell.id := by
        intro mode
        rw [roots]
        exact credits_retag_other owner tail target.id cell.id reference different .owned mode
      refine {previous with counts := ?_}
      simpa only [Cell.CountsRelated, credit] using previous.counts
  · intro root member
    change root ∈ {owner with mode := .owned} :: tail at member
    rcases List.mem_cons.mp member with equal | member
    · subst root
      have realized := old.roots owner ownerMember
      simp only [RootRelated, reference] at realized ⊢
      obtain ⟨cell, cellMember, sameId, pointer, _⟩ := realized
      have same := eq_of_nodup_keys Cell.id heap.cells ids cell target cellMember targetMember
          sameId
      subst cell
      exact ⟨{target with phase := .live value}, List.mem_cons_self, rfl, pointer, Or.inl rfl⟩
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
            have isStorage : root.mode = .storage := by simpa only [Cell.ModeAllowed,
                raw] using mode
            have positive := credits_pos_of_member tail root member .storage target.id isStorage
              (rootValue.trans (congrArg Value.object sameId.symm))
            rw [tailZero] at positive
            omega
          · exact ⟨cell, List.mem_cons_of_mem _ cellMember, sameId, pointer, mode⟩
  · intro cell member unpaged
    change cell ∈ {target with phase := .live value} :: rest at member
    rcases List.mem_cons.mp member with equal | member
    · subst cell
      obtain ⟨v, persistent⟩ := old.unpagedPersistent target targetMember unpaged
      rw [raw] at persistent
      cases persistent
    · exact old.unpagedPersistent cell (restMember cell member) unpaged

theorem Cell.raw_to_owned_exclusive (target : Cell α) (roots : List Root) (state : Mach)
    (old : target.Related roots state) (raw : target.phase = .raw)
    (owner : Root) (tail : List Root) (sameRoots : roots = owner :: tail)
    (storage : owner.mode = .storage) (reference : owner.value = .object target.id) (value : α) :
    ({target with phase := .live value} : Cell α).Exclusive
        ({owner with mode := .owned} :: tail) := by
  have counts := old.counts
  simp only [Cell.CountsRelated, raw, sameRoots, credits_cons, storage, reference] at counts
  have ownedZero : credits tail .owned target.id = 0 := by simpa using counts.2.1
  have borrowZero : credits tail .borrowed target.id = 0 := by simpa using counts.2.2.1
  refine ⟨⟨value, rfl⟩, ?_, ?_⟩
  · simp [credits_cons, reference, ownedZero]
  · simp [credits_cons, reference, borrowZero]

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
