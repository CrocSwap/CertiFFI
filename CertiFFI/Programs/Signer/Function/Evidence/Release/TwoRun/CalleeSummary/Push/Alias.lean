/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HeapPush
/-!
# `Release.TwoRun.CalleeSummary.Push.Alias`: why `PushedX` asks for an exclusive reading (D2309 C1)

The counterexample to the retired push post (`Push.SpecX` doc), in Lean:
- `alias_reading`: from any entry reading, a register `r` holding the target's base (outside the
  scratch set, not yet a root) gives a second entry reading with a borrowed alias root in `r`,
  in which the target is not `Exclusive` (`CountsRelated` ties `rc` to owned credits only).
- `alias_kept_not_exclusive`: a related heap keeping that alias root, with a cell at the alias's
  base, does not hold that cell exclusively.
- `alias_at_return`: on the fast path the alias register and `X0` both still hold the object
  at the return (`gAt 19`).
So no post can keep every caller root (`tail`) and make the result exclusive for every entry
reading; `PushedX` asks it for exclusive readings only.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push (Entry BHeap BCell)
set_option autoImplicit false

/-- A borrowed reference to `target` in register `r`, with a fresh root id. -/
def aliasRoot (heap : BHeap) (target : BCell) (r : Fin 31) : Root :=
  { id := heap.geometry.nextRoot, location := .register r, value := .object target.id,
    mode := .borrowed }

/-- `heap` with the alias root appended. -/
def withAlias (heap : BHeap) (target : BCell) (r : Fin 31) : BHeap :=
  { heap with geometry := { heap.geometry with
      roots := heap.geometry.roots ++ [aliasRoot heap target r]
      nextRoot := heap.geometry.nextRoot + 1 } }

theorem credits_alias (heap : BHeap) (target : BCell) (r : Fin 31) (mode : RootMode)
    (id : ObjectId) : credits (heap.geometry.roots ++ [aliasRoot heap target r]) mode id =
      credits heap.geometry.roots mode id +
        (if mode = .borrowed ∧ target.id = id then 1 else 0) := by
  by_cases h1 : mode = .borrowed
  · subst h1
    by_cases h2 : target.id = id
    · subst h2; simp [credits, List.filter_append, aliasRoot]
    · simp [credits, List.filter_append, aliasRoot, h2]
  · simp [credits, List.filter_append, aliasRoot, h1, Ne.symm h1]

/-- **A second entry reading with a borrowed alias, not exclusive.** -/
theorem alias_reading {heap : BHeap} {target : BCell} {rest : List BCell} {owner : Root}
    {tail : List Root} {value : List (BitVec 8)} {M : Mach} {sp : BitVec 64} (r : Fin 31)
    (he : Entry heap target rest owner tail value M sp) (hr : M.gpr.get r = target.base)
    (hfree : ∀ root, root ∈ heap.geometry.roots → root.location ≠ .register r)
    (hs : r.val ≠ 8 ∧ r.val ≠ 9 ∧ r.val ≠ 19 ∧ r.val ≠ 29 ∧ r.val ≠ 30) :
    Entry (withAlias heap target r) target rest owner (tail ++ [aliasRoot heap target r]) value
        M sp ∧ ¬ target.Exclusive (withAlias heap target r).geometry.roots := by
  obtain ⟨rel, cells, roots, owned, reference, location, live, byteArray, scratch, stk, slots⟩ :=
    he
  have tmem : target ∈ heap.cells := by rw [cells]; exact List.mem_cons_self
  have ids : (heap.cells.map SArray.Cell.id).Nodup := by
    have h := rel.footprint.objectIds
    rw [rel.footprintCells, List.map_map] at h
    exact h
  have fr := rel.footprint
  have memA : ∀ root, root ∈ heap.geometry.roots ++ [aliasRoot heap target r] →
      root ∈ heap.geometry.roots ∨ root = aliasRoot heap target r := by
    intro root h
    simpa using h
  have rel' : (withAlias heap target r).Related M := by
    refine {
      footprintCells := rel.footprintCells
      footprint := { fr with
        rootIds := ?_, rootLocations := ?_, rootFresh := ?_, rootAdmitted := ?_,
        rootSlot := ?_, rootSlotsApart := ?_ }
      cells := ?_
      roots := ?_
      unpagedPersistent := rel.unpagedPersistent }
    · show ((heap.geometry.roots ++ [aliasRoot heap target r]).map Root.id).Nodup
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨fr.rootIds, by simp, fun a ha b hb hab => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton, aliasRoot] at hb
      obtain ⟨root, hm, rfl⟩ := List.mem_map.mp ha
      have := fr.rootFresh root hm
      omega
    · show ((heap.geometry.roots ++ [aliasRoot heap target r]).map Root.location).Nodup
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨fr.rootLocations, by simp,
        fun a ha b hb hab => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton, aliasRoot] at hb
      obtain ⟨root, hm, rfl⟩ := List.mem_map.mp ha
      exact hfree root hm (hab.trans hb)
    · intro root h
      rcases memA root h with h | rfl
      · have := fr.rootFresh root h
        show root.id < heap.geometry.nextRoot + 1
        omega
      · show heap.geometry.nextRoot < heap.geometry.nextRoot + 1
        omega
    · intro root h
      rcases memA root h with h | rfl
      · exact fr.rootAdmitted root h
      · trivial
    · intro root h address hl
      rcases memA root h with h | rfl
      · exact fr.rootSlot root h address hl
      · cases hl
    · intro first h1 second h2 hid a b ha hb
      rcases memA first h1 with h1 | rfl
      · rcases memA second h2 with h2 | rfl
        · exact fr.rootSlotsApart first h1 second h2 hid a b ha hb
        · cases hb
      · cases ha
    · intro cell cm
      have old := rel.cells cell cm
      refine { old with counts := ?_ }
      have counts := old.counts
      by_cases hid : target.id = cell.id
      · have := eq_of_nodup_keys SArray.Cell.id heap.cells ids target cell tmem cm hid
        subst this
        show SArray.Cell.CountsRelated target (heap.geometry.roots ++ [aliasRoot heap target r]) M
        simp only [SArray.Cell.CountsRelated, live] at counts ⊢
        simpa [credits_alias] using counts
      · show SArray.Cell.CountsRelated cell (heap.geometry.roots ++ [aliasRoot heap target r]) M
        cases hph : cell.phase <;> simp only [SArray.Cell.CountsRelated, hph] at counts ⊢ <;>
          simpa [credits_alias, hid] using counts
    · intro root h
      rcases memA root h with h | rfl
      · exact rel.roots root h
      · exact ⟨target, tmem, rfl, hr, by simp [SArray.Cell.ModeAllowed, live, aliasRoot]⟩
  refine ⟨⟨rel', cells, ?_, owned, reference, location, live, byteArray, ?_, stk, ?_⟩, ?_⟩
  · show heap.geometry.roots ++ [aliasRoot heap target r] = owner :: (tail ++ _)
    rw [roots]; rfl
  · intro root h reg hl
    rcases memA root h with h | rfl
    · exact scratch root h reg hl
    · cases hl; exact hs
  · intro root h address hl
    rcases memA root h with h | rfl
    · exact slots root h address hl
    · cases hl
  · rintro ⟨-, -, hb⟩
    have := credits_alias heap target r .borrowed target.id
    simp only [true_and, ↓reduceIte] at this
    change credits (heap.geometry.roots ++ [aliasRoot heap target r]) .borrowed target.id = 0
      at hb
    omega

/-- **A kept alias root denies exclusivity** of the cell at its base. -/
theorem alias_kept_not_exclusive {heap' : BHeap} {N : Mach} {cell : BCell} (nr : Root)
    (hrel : heap'.Related N) (hm : nr ∈ heap'.geometry.roots) (hb : nr.mode = .borrowed)
    {id : ObjectId} (hv : nr.value = .object id) (hcell : cell ∈ heap'.cells)
    (hread : nr.location.read N = cell.base) : ¬ cell.Exclusive heap'.geometry.roots := by
  rintro ⟨-, -, hzero⟩
  have hrr := hrel.roots nr hm
  unfold SArray.RootRelated at hrr
  rw [hv] at hrr
  obtain ⟨c', cm', cid, cread, -⟩ := hrr
  have bases : (heap'.cells.map SArray.Cell.base).Nodup := by
    have h := hrel.footprint.objectBases
    rw [hrel.footprintCells, List.map_map] at h
    exact h
  have same : c' = cell :=
    eq_of_nodup_keys SArray.Cell.base heap'.cells bases c' cell cm' hcell (cread.symm.trans hread)
  subst same
  have hin : nr ∈ heap'.geometry.roots.filter
      (fun root => decide (root.mode = .borrowed ∧ root.value = .object c'.id)) :=
    List.mem_filter.mpr ⟨hm, by simp [hb, hv, cid]⟩
  have := List.length_pos_of_mem hin
  unfold credits at hzero
  omega

/-- **On the fast path the alias and `X0` both hold the object at the return.** -/
theorem alias_at_return (e : Ent) (r : Fin 31) (h8 : r.val ≠ 8) (h9 : r.val ≠ 9)
    (hr : e.g0.get r = e.a) : (e.gAt 19).get r = (e.gAt 19)[0] := by
  rw [vget, e.g19_lo r.val r.isLt h8 h9, e.g19_0]
  exact hr

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
