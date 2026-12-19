/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Init

@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
set_option autoImplicit false

/-- Byte interval, load bias and cardinality for an ordered chunk of relative
relocations. The upper bound is exclusive. No duplicate destination fits. -/
structure Relocations (bias lo hi count : Nat) (xs : List (Nat × Nat)) : Prop where
  length : xs.length = count
  unique : (xs.map Prod.fst).Nodup
  bounds : ∀ x ∈ xs, lo ≤ x.1 ∧ x.1 % 8 = 0 ∧ x.1 + 8 ≤ hi ∧ bias + x.2 < 2^55

def checkRelative (bias hi : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | _, n, [] => n == 0
  | lo, n, x :: xs =>
    decide (lo ≤ x.1) && x.1 % 8 == 0 && decide (x.1 + 8 ≤ hi) &&
    decide (bias + x.2 < 2^55) && decide (0 < n) &&
    checkRelative bias hi (x.1 + 8) (n - 1) xs

theorem checkRelative_sound {bias lo hi count : Nat} {xs : List (Nat × Nat)}
    (h : checkRelative bias hi lo count xs = true) :
    Relocations bias lo hi count xs := by
  induction xs generalizing lo count with
  | nil =>
    simp [checkRelative] at h
    exact ⟨h.symm, by simp, by simp⟩
  | cons x xs ih =>
    simp only [checkRelative, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨low, align⟩, high⟩, room⟩, pos⟩, tail⟩ := h
    obtain ⟨len, nd, rng⟩ := ih tail
    refine ⟨by rw [List.length_cons, len]; omega, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nd⟩
      intro bad
      obtain ⟨y, hy, he⟩ := List.mem_map.mp bad
      have := (rng y hy).1
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨low, align, high, room⟩
      · have t := rng y hy
        exact ⟨by omega, t.2⟩

theorem Relocations.join {bias lo mid hi n m : Nat} {xs ys : List (Nat × Nat)}
    (left : Relocations bias lo mid n xs) (right : Relocations bias mid hi m ys)
    (lower : lo ≤ mid) (upper : mid ≤ hi) :
    Relocations bias lo hi (n + m) (xs ++ ys) := by
  refine ⟨by rw [List.length_append, left.length, right.length], ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨left.unique, right.unique, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have := (left.bounds a ha).2.2.1
    have := (right.bounds b hb).1
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨l, a, u, b⟩ := left.bounds x h
      exact ⟨l, a, Nat.le_trans u upper, b⟩
    · have t := right.bounds x h
      exact ⟨Nat.le_trans lower t.1, t.2⟩

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
