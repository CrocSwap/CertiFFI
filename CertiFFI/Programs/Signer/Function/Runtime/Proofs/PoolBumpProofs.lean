/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PoolBump
/-!
# CertiFFI.Programs.Signer.Function.Runtime.Proofs.PoolBumpProofs

AllocSmallIn P1a: every block `v2_pool_mmap`'s run hands out lies inside the pool, is page-aligned
and covers the request, and the stored bump offset is its end. The only hypothesis is that the
pool does not wrap the address space.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime.PoolBump

theorem alignOf_cases (size : BitVec 64) :
    alignOf size = 0x1000#64 ∨ alignOf size = 0x2000#64 ∨ alignOf size = 0x4000#64 ∨
      alignOf size = 0x8000#64 ∨ alignOf size = 0x10000#64 := by
  have e1 : (0x1000#64 <<< 1) = 0x2000#64 := by decide
  have e2 : (0x2000#64 <<< 1) = 0x4000#64 := by decide
  have e3 : (0x4000#64 <<< 1) = 0x8000#64 := by decide
  have e4 : (0x8000#64 <<< 1) = 0x10000#64 := by decide
  simp only [alignOf, alignLoop, e1, e2, e3, e4]
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  split
  · exact .inr (.inr (.inl rfl))
  split
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr rfl)))

theorem startOf_aligned (size next base : BitVec 64) : startOf size next base &&& 0xfff#64 = 0#64 := by
  unfold startOf
  rw [BitVec.and_assoc]
  rcases alignOf_cases size with h | h | h | h | h <;> rw [h] <;> simp (config := { decide := true })

/-- **P1a.** A successful run of `v2_pool_mmap` returns `r` with `[r, r + lenOf size)` inside
`[base, base + poolBytes)`, `r` page-aligned, `lenOf size ≥ size`, and stores `next' = r - base +
lenOf size`, the offset of the block's end. -/
theorem run_some {size prot flags fd next base r n' : BitVec 64}
    (hb : base.toNat + 0x14000000 < 2 ^ 64) (h : run size prot flags fd next base = some (r, n')) :
    base.toNat ≤ r.toNat ∧ r.toNat + (lenOf size).toNat ≤ base.toNat + 0x14000000 ∧
      size.toNat ≤ (lenOf size).toNat ∧ r &&& 0xfff#64 = 0#64 ∧
      n'.toNat + base.toNat = r.toNat + (lenOf size).toNat := by
  unfold run at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, ?_, ?_, startOf_aligned size next base, ?_⟩ <;>
  · generalize startOf size next base = S at *
    generalize lenOf size = L at *
    unfold poolBytes at *
    bv_omega

/-- Non-vacuity witness for `run_some`: a one-page anonymous RW request at bump offset 0 succeeds,
at the pool base. -/
theorem run_witness :
    run 0x1000#64 3#64 0x22#64 0xffffffffffffffff#64 0#64 0x4a0000#64 =
      some (0x4a0000#64, 0x1000#64) := by decide

end CertiFFI.Programs.Signer.Runtime.PoolBump
