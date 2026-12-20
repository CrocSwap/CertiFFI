/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Strlen
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Memset
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Memcpy
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.MemmoveBack
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.StrlenPaths
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.MemsetPaths
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.MemcpyPaths
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.MemmovePaths

/-! The scratch walks' tables are the generated listings: same words, same row-to-word index,
same pc column. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.Bind
set_option autoImplicit false
set_option maxRecDepth 20000

namespace Strlen
theorem words_eq : ∀ i, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.words i = CertiFFI.Programs.Signer.Runtime.Listings.Strlen.words i
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | _ + 5 => rfl

theorem sidx_eq (T k : Nat) : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.sidx T k = CertiFFI.Programs.Signer.Runtime.Listings.Strlen.Loop.sidx T k := rfl

theorem pc_eq (base ret : BitVec 64) (T k : Nat) :
    CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.pcAt base ret T k = CertiFFI.Programs.Signer.Runtime.Listings.Strlen.Loop.pcAt base ret T k := rfl

/-- The strlen walk's table reads the generated listing: `n + 1` trips of the generated loop. -/
theorem table_eq (e : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Ent) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.table e).len = 2 * (e.n + 1) + 4 ∧
    (∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.table e).word k = CertiFFI.Programs.Signer.Runtime.Listings.Strlen.words (CertiFFI.Programs.Signer.Runtime.Listings.Strlen.Loop.sidx (e.n + 1) k)) ∧
    ∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.table e).pc k = CertiFFI.Programs.Signer.Runtime.Listings.Strlen.Loop.pcAt e.entry e.g0[30] (e.n + 1) k :=
  ⟨by show 2 * e.n + 6 = _; omega, fun k => words_eq _, fun _ => rfl⟩
end Strlen

namespace Memset
theorem words_eq : ∀ i, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.words i = CertiFFI.Programs.Signer.Runtime.Listings.Memset.words i
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | _ + 5 => rfl

theorem initial_eq : ∀ k, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.initial k = CertiFFI.Programs.Signer.Runtime.Listings.Memset.Loop.initial k
  | 0 => rfl | _ + 1 => rfl

theorem sidx_eq (n k : Nat) : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.sidx n k = CertiFFI.Programs.Signer.Runtime.Listings.Memset.Loop.sidx n k := by
  unfold CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.sidx CertiFFI.Programs.Signer.Runtime.Listings.Memset.Loop.sidx
  rw [initial_eq]

theorem pc_eq (base ret : BitVec 64) (n k : Nat) :
    CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.pcAt base ret n k = CertiFFI.Programs.Signer.Runtime.Listings.Memset.Loop.pcAt base ret n k := by
  unfold CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.pcAt CertiFFI.Programs.Signer.Runtime.Listings.Memset.Loop.pcAt
  rw [sidx_eq]

theorem table_eq (e : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Ent) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.table e).len = 3 * e.n + 3 ∧
    (∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.table e).word k = CertiFFI.Programs.Signer.Runtime.Listings.Memset.words (CertiFFI.Programs.Signer.Runtime.Listings.Memset.Loop.sidx e.n k)) ∧
    ∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.table e).pc k = CertiFFI.Programs.Signer.Runtime.Listings.Memset.Loop.pcAt e.entry e.g0[30] e.n k :=
  ⟨rfl, fun k => by show CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.words _ = _; rw [words_eq, sidx_eq], fun k => pc_eq _ _ _ _⟩
end Memset

namespace Memcpy
theorem words_eq : ∀ i, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.words i = CertiFFI.Programs.Signer.Runtime.Listings.Memcpy.words i
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | _ + 6 => rfl

theorem initial_eq : ∀ k, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.initial k = CertiFFI.Programs.Signer.Runtime.Listings.Memcpy.Loop.initial k
  | 0 => rfl | _ + 1 => rfl

theorem sidx_eq (n k : Nat) : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.sidx n k = CertiFFI.Programs.Signer.Runtime.Listings.Memcpy.Loop.sidx n k := by
  unfold CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.sidx CertiFFI.Programs.Signer.Runtime.Listings.Memcpy.Loop.sidx
  rw [initial_eq]

theorem pc_eq (base ret : BitVec 64) (n k : Nat) :
    CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.pcAt base ret n k = CertiFFI.Programs.Signer.Runtime.Listings.Memcpy.Loop.pcAt base ret n k := by
  unfold CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.pcAt CertiFFI.Programs.Signer.Runtime.Listings.Memcpy.Loop.pcAt
  rw [sidx_eq]

theorem table_eq (e : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Ent) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.table e).len = 4 * e.n + 3 ∧
    (∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.table e).word k = CertiFFI.Programs.Signer.Runtime.Listings.Memcpy.words (CertiFFI.Programs.Signer.Runtime.Listings.Memcpy.Loop.sidx e.n k)) ∧
    ∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.table e).pc k = CertiFFI.Programs.Signer.Runtime.Listings.Memcpy.Loop.pcAt e.entry e.g0[30] e.n k :=
  ⟨rfl, fun k => by show CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.words _ = _; rw [words_eq, sidx_eq], fun k => pc_eq _ _ _ _⟩
end Memcpy

namespace Memmove
theorem words_eq : ∀ i, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.words i = CertiFFI.Programs.Signer.Runtime.Listings.Memmove.words i
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl
  | _ + 20 => rfl

theorem forward_sidx (e : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Ent) (k : Nat) :
    e.sidx k = CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Forward.sidx e.n k := by
  unfold CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Ent.sidx CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Forward.sidx
  by_cases h : k < 5
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl
  · have a : ¬ k < 4 := by omega
    have b : ¬ k = 4 := by omega
    simp only [h, a, b, ↓reduceIte]

/-- The forward memmove walk's table reads the generated listing. -/
theorem forward_eq (e : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Ent) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e).len = 6 * e.n + 6 ∧
    (∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e).word k = CertiFFI.Programs.Signer.Runtime.Listings.Memmove.words (CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Forward.sidx e.n k)) ∧
    ∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e).pc k = CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Forward.pcAt e.entry e.g0[30] e.n k := by
  refine ⟨rfl, fun k => ?_, fun k => ?_⟩
  · show CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.words _ = _
    rw [words_eq, forward_sidx]
  · show e.pcAt k = _
    unfold CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Ent.pcAt CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Forward.pcAt
    rw [forward_sidx]

theorem backward_sidx (e : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Ent) (k : Nat) :
    CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.sidx e k = CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Backward.sidx e.n k := by
  unfold CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.sidx CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Backward.sidx
  by_cases h : k < 6
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [h, ↓reduceIte]

/-- The backward memmove walk's table reads the generated listing. -/
theorem backward_eq (e : CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Ent) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.table e).len = 6 * e.n + 7 ∧
    (∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.table e).word k =
      CertiFFI.Programs.Signer.Runtime.Listings.Memmove.words (CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Backward.sidx e.n k)) ∧
    ∀ k, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.table e).pc k = CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Backward.pcAt e.entry e.g0[30] e.n k := by
  refine ⟨rfl, fun k => ?_, fun k => ?_⟩
  · show CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.words _ = _
    rw [words_eq, backward_sidx]
  · show CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.pcAt e k = _
    unfold CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.pcAt CertiFFI.Programs.Signer.Runtime.Listings.Memmove.Backward.pcAt
    rw [backward_sidx]
end Memmove

end CertiFFI.Programs.Signer.Runtime.Bind
end
