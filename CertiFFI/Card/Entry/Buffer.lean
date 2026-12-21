/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Heap
public import CertiFFI.Grades.Interface.Relation

/-! Install an argument in a contiguous physical buffer of a mapped entry state.
A single lookup theorem handles the entire range, including zero-length buffers. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
set_option autoImplicit false

structure Buffer where
  base : Nat
  size : Nat

namespace Buffer

def contains (b : Buffer) (p : Nat) : Prop := b.base ≤ p ∧ p < b.base + b.size

def install (b : Buffer) (s : State) (bytes : Nat → BitVec 8) : State :=
  let m := (List.range b.size).foldl (fun m i => m.insert (b.base + i) (bytes i)) s.mem
  { s with mem := m }

variable {b : Buffer} {s : State} {bytes left right : Nat → BitVec 8} {p : Nat}

private theorem lookup (b : Buffer) (bytes : Nat → BitVec 8) (p : Nat)
    (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a i => a.insert (b.base + i) (bytes i)) m).get? p =
      if b.base ≤ p ∧ p - b.base ∈ l then some (bytes (p - b.base)) else m.get? p := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons,ih,List.mem_cons]
    by_cases eq : b.base + i = p
    · subst p
      simp [Std.ExtHashMap.get?_eq_getElem?]
    · by_cases h : b.base ≤ p
      · have ne : p - b.base ≠ i := by omega
        simp [h,ne,Std.ExtHashMap.get?_eq_getElem?,Std.ExtHashMap.getElem?_insert,eq]
      · simp [h,Std.ExtHashMap.get?_eq_getElem?,Std.ExtHashMap.getElem?_insert,eq]

theorem inside (h : b.contains p) :
    (b.install s bytes).mem.get? p = some (bytes (p - b.base)) := by
  unfold contains at h
  simp only [install,lookup,List.mem_range]
  rw [ite_eq_left (by omega)]

theorem outside (h : ¬ b.contains p) :
    (b.install s bytes).mem.get? p = s.mem.get? p := by
  unfold contains at h
  simp only [install,lookup,List.mem_range]
  rw [ite_eq_right (by omega)]

theorem edit (w : ∀ q, b.contains q → WritablePage s q) :
    HeapEdit s (b.install s bytes) := by
  refine ⟨rfl,fun q diff => ?_⟩
  have h : b.contains q := Classical.byContradiction fun out => diff (outside out)
  exact ⟨by rw [inside h]; rfl,w q h⟩

theorem publicEq {secret : Nat → Prop} (cover : ∀ q, b.contains q → secret q)
    (h : ¬ secret p) :
    (b.install s left).mem.get? p = (b.install s right).mem.get? p := by
  have out := mt (cover p) h
  rw [outside out,outside out]

theorem different {i : Nat} (hi : i < b.size) (ne : left i ≠ right i) :
    (b.install s left).mem.get? (b.base + i) ≠ (b.install s right).mem.get? (b.base + i) := by
  have h : b.contains (b.base + i) := by unfold contains; omega
  rw [inside h,inside h,Nat.add_sub_cancel_left]
  exact fun eq => ne (Option.some.inj eq)

/-- A policy can hide additional bytes. Distinctness still has a concrete
witness at the differing argument byte, independent of that choice. -/
theorem pair (pub : List Loc) (secret : Nat → Prop)
    (cover : ∀ q, b.contains q → secret q)
    {i : Nat} (hi : i < b.size) (ne : left i ≠ right i) :
    Grades.LowEq (Grades.SecPolicy.ofLocs pub (fun q => ¬ secret q))
      (b.install s left) (b.install s right) ∧
    ∃ q, secret q ∧ (b.install s left).mem.get? q ≠ (b.install s right).mem.get? q := by
  refine ⟨⟨rfl,⟨fun l _ => UserView.LocAlg.copy_self l s.regs,rfl,rfl⟩,fun _ h => publicEq cover h⟩,
    b.base + i,cover _ ?_,different hi ne⟩
  unfold contains
  omega

end Buffer
end CertiFFI.Card.Entry
end
