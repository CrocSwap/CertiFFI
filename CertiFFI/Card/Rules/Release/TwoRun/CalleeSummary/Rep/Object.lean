/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.ObjectDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Base
/-!
# `CalleeSummary.Rep.Object`: values, roots, credits, scalar-constructor cells

Ported from lean-runtime `Representation/{Value,Object,Credits}` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

/-! Logical values and reference roots for the first sequential heap relation.
A scalar is an immediate odd word. Heap references name logical cells; their
physical pointer is established by the heap realization, not guessed from RC. -/

namespace Scalar

theorem tagged (value : BitVec 63) : (encode value).getLsbD 0 = true := by
  unfold encode
  rw [BitVec.append_eq, BitVec.getLsbD_append]
  rfl

theorem roundtrip (value : BitVec 63) : decode (encode value) = some value := by
  unfold decode
  rw [tagged value]
  simp only [ite_true, Option.some.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', encode, BitVec.append_eq, BitVec.getLsbD_append]
  simp only [hi, decide_true, Bool.true_and]
  have : ¬ (1 + i < 1) := by omega
  simp only [this, ite_false, show 1 + i - 1 = i by omega]

theorem nonzero (value : BitVec 63) : encode value ≠ 0#64 := by
  intro h
  have := tagged value
  rw [h] at this
  simp at this

end Scalar

theorem credits_cons (root : Root) (roots : List Root) (mode : RootMode) (id : ObjectId) :
    credits (root :: roots) mode id =
      (if root.mode = mode ∧ root.value = .object id then 1 else 0) + credits roots mode id := by
  simp [credits, List.filter_cons]
  split <;> simp_all [Nat.add_comm]

namespace Cell

theorem exclusive_rc_one (cell : Cell α) (roots : List Root) (state : Mach)
    (related : cell.Related roots state) (exclusive : cell.Exclusive roots) :
    (Header.read cell.base state).rc = 1#32 := by
  rcases exclusive with ⟨⟨value, phase⟩, owned, _⟩
  have count := related.counts
  simp only [CountsRelated, phase] at count
  apply BitVec.eq_of_toNat_eq
  simpa [owned] using count.1

theorem live_rc_one_unique (cell : Cell α) (roots : List Root) (state : Mach)
    (related : cell.Related roots state) (value : α) (phase : cell.phase = .live value)
    (rc : (Header.read cell.base state).rc = 1#32)
    (noBorrows : credits roots .borrowed cell.id = 0) : cell.Exclusive roots := by
  have count := related.counts
  simp only [CountsRelated, phase] at count
  refine ⟨⟨value, phase⟩, ?_, noBorrows⟩
  simpa [rc] using count.1.symm

end Cell

theorem credits_owned_cons (root : Root) (roots : List Root) (target id : ObjectId)
    (owned : root.mode = .owned) (value : root.value = .object target) (mode : RootMode) :
    credits (root :: roots) mode id = credits roots mode id +
      (if mode = .owned ∧ id = target then 1 else 0) := by
  rw [credits_cons, owned, value]
  by_cases same : id = target
  · subst id
    cases mode <;> simp [Nat.add_comm]
  · have different : target ≠ id := Ne.symm same
    cases mode <;> simp [same, different]

/-- Uniqueness of logical keys gives equality of represented cells without
requiring decidable equality of consumer payload predicates. -/
theorem eq_of_nodup_keys {β γ : Type _} (key : β → γ) (items : List β)
    (unique : (items.map key).Nodup) (first second : β)
    (hf : first ∈ items) (hs : second ∈ items) (same : key first = key second) :
    first = second := by
  induction items with
  | nil => simp at hf
  | cons head tail ih =>
      have nodup := List.nodup_cons.mp unique
      simp only [List.mem_cons] at hf hs
      rcases hf with rfl | hf <;> rcases hs with rfl | hs
      · rfl
      · exact False.elim (nodup.1 (List.mem_map.mpr ⟨second, hs, same.symm⟩))
      · exact False.elim (nodup.1 (List.mem_map.mpr ⟨first, hf, same⟩))
      · exact ih nodup.2 hf hs

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
