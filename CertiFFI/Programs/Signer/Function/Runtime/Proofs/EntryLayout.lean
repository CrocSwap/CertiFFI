/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Interface.Facts

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryLayout
open Facts
set_option autoImplicit false

/-- The 140-byte card is in the executable load. Each code file page
lies strictly after load zero's last file page and before both other
loads. The file comparison assumes PT_LOAD 0 starts at file offset zero,
as in D-CT0LAYOUT.py. The generated load0Vaddr alone gives only the VA. -/
theorem code_pages :
    loadCount = 4 ∧ load0Flags = 4 ∧ load1Flags = 5 ∧ lessThanBitSize = 140 ∧
    ∀ j < 140, let va := lessThanBitOff + j
               let page := (va - load1Vaddr + load1Off) / 4096
               load1Vaddr ≤ va ∧ va < load1Vaddr + load1Filesz ∧
               (load0Filesz - 1) / 4096 < page ∧ page < load2Off / 4096 ∧
               page < load3Off / 4096 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  dsimp only [lessThanBitOff, load1Vaddr, load1Filesz, load1Off, load0Filesz, load2Off, load3Off]
  omega

/-- Spatial arithmetic for one operand. The caller still has to establish
which object was supplied and its slot, including the current pool bound.
No VA comparison here gives a PFN or proves residency or ownership. -/
theorem operand (lb p : BitVec 64) (next : Nat)
    (aligned : lb.toNat % 4096 = 0) (fits : lb.toNat + v2PoolOff + v2PoolSize < 2 ^ 55)
    (source : (∃ slot : Nat, p.toNat = lb.toNat + load0Vaddr + 8 * slot ∧
      8 * slot + 40 ≤ load0Filesz) ∨
      (∃ slot : Nat, p.toNat = lb.toNat + v2PoolOff + 8 * slot ∧
        8 * slot + 40 ≤ next ∧ next ≤ v2PoolSize)) :
    p.toNat % 8 = 0 ∧ p.toNat + 40 ≤ 2 ^ 55 ∧
    ∀ i < 32, ∀ j < 140,
      (p + 8#64 + BitVec.ofNat 64 i).toNat / 4096 ≠
        (lb + BitVec.ofNat 64 lessThanBitOff + BitVec.ofNat 64 j).toNat / 4096 := by
  have addr : p.toNat % 8 = 0 := by
    have small : lb.toNat % 8 = 0 := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 4096), aligned]
    rcases source with ⟨slot, pos, _⟩ | ⟨slot, pos, _⟩ <;>
      rw [pos, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.add_mod, small] <;>
      decide
  have split : p.toNat + 40 ≤ 2 ^ 55 ∧
      (p.toNat + 40 ≤ lb.toNat + load0Filesz ∨ lb.toNat + v2PoolOff ≤ p.toNat) := by
    unfold v2PoolOff v2PoolSize at fits
    unfold v2PoolOff v2PoolSize load0Vaddr load0Filesz at source
    unfold v2PoolOff load0Filesz
    rcases source with ⟨slot, pos, bound⟩ | ⟨slot, pos, bound, cap⟩ <;> omega
  obtain ⟨b, side⟩ := split
  refine ⟨addr, b, ?_⟩
  intro i hi j hj
  unfold v2PoolOff v2PoolSize at fits
  unfold load0Filesz v2PoolOff at side
  have add (x : BitVec 64) (u v : Nat) (bound : x.toNat + u + v < 2 ^ 64) :
      (x + BitVec.ofNat 64 u + BitVec.ofNat 64 v).toNat = x.toNat + u + v := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show u < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show x.toNat + u < 2 ^ 64 by omega), Nat.mod_eq_of_lt bound]
  rw [add p 8 i (by omega), add lb lessThanBitOff j (by unfold lessThanBitOff; omega)]
  unfold lessThanBitOff
  omega

/-- A relocated read-only constant and a pool slot eight bytes into a
page exercise both sources. The latter is deliberately not 16-aligned.
The pool starts in zero-fill beyond the last file-backed page. -/
theorem examples :
    let r := BitVec.ofNat 64 (4096 + scalarModulusValueOff)
    let p := BitVec.ofNat 64 (4096 + v2PoolOff + 8)
    scalarModulusValueSize = 40 ∧
    (scalarModulusValueOff + 39) / 4096 < load1Off / 4096 ∧
    (load3Vaddr + load3Filesz - 1) / 4096 < v2PoolOff / 4096 ∧
    v2PoolOff + v2PoolSize ≤ load3Vaddr + load3Memsz ∧
    p.toNat % 16 = 8 ∧
    ∀ o, o = r ∨ o = p → o.toNat % 8 = 0 ∧
      ∀ i < 32, ∀ j < 140,
        (o + 8#64 + BitVec.ofNat 64 i).toNat / 4096 ≠
          (4096#64 + BitVec.ofNat 64 lessThanBitOff + BitVec.ofNat 64 j).toNat / 4096 := by
  intro r p
  refine ⟨by decide, by decide, by decide, by decide, by decide +revert, ?_⟩
  intro o ho
  obtain ⟨aligned, _, apart⟩ := operand 4096#64 o 4096 (by decide) (by decide) (by
    rcases ho with rfl | rfl
    · exact .inl ⟨scalarModulusValueOff / 8, by decide +revert, by decide⟩
    · exact .inr ⟨1, by decide +revert, by decide, by decide⟩)
  exact ⟨aligned, apart⟩

/-- An aligned object can fit at the end of load zero and have limb
bytes on the first file page of load one, with load zero based at file
offset zero as in code_pages. A range check alone would
miss the additional shared-page exclusion. -/
theorem shared_boundary :
    ∃ off : Nat, off % 8 = 0 ∧ off + 40 ≤ load0Filesz ∧
      (off + 8 + 31) / 4096 = load1Off / 4096 :=
  ⟨(load0Filesz / 8) * 8 - 40, by decide, by decide, by decide⟩

end CertiFFI.Programs.Signer.Runtime.EntryLayout
