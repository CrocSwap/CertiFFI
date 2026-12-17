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

theorem startOf_aligned (size next base : BitVec 64) :
    startOf size next base &&& 0xfff#64 = 0#64 := by
  unfold startOf
  rw [BitVec.and_assoc]
  rcases alignOf_cases size with h | h | h | h | h <;> rw [h] <;>
    simp (config := { decide := true })

/-- **P1a.** A successful run of `v2_pool_mmap` returns `r` with `[r, r + lenOf size)` inside
`[base, base + poolBytes)`, `r` page-aligned, `lenOf size ≥ size`, and stores `next' = r - base +
lenOf size`, the offset of the block's end.
NOT CITABLE: D2049 full-window witness OPEN, AllocSmallIn OPEN. -/
theorem run_some {size prot flags fd next base r n' : BitVec 64}
    (hb : base.toNat + Facts.v2PoolSize < 2 ^ 64)
    (h : run size prot flags fd next base = some (r, n')) :
    base.toNat ≤ r.toNat ∧ r.toNat + (lenOf size).toNat ≤ base.toNat + Facts.v2PoolSize ∧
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

/-- Rounding down to a multiple of `2 ^ n` loses less than `2 ^ n`. -/
theorem floor_ge (X : BitVec 64) (n : Nat) : X.toNat + 1 ≤ (X >>> n <<< n).toNat + 2 ^ n := by
  have hX := X.isLt
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have h1 := Nat.mod_add_div X.toNat (2 ^ n)
  have h2 := Nat.mod_lt X.toNat hp
  have h3 : X.toNat / 2 ^ n * 2 ^ n ≤ X.toNat := Nat.div_mul_le_self _ _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mul_comm] at h1
  omega

theorem startOf_ge (size next base : BitVec 64)
    (hw : base.toNat + next.toNat + 0x10000 < 2 ^ 64) :
    next.toNat + base.toNat ≤ (startOf size next base).toNat := by
  unfold startOf
  rcases alignOf_cases size with h | h | h | h | h <;> rw [h]
  · rw [show -(0x1000#64) = BitVec.allOnes 64 <<< 12 from by decide, ← BitVec.shiftLeft_ushiftRight]
    have := floor_ge (0x1000#64 - 1#64 + (next + base)) 12
    generalize (0x1000#64 - 1#64 + (next + base)) >>> 12 <<< 12 = R at *
    have : (2 : Nat) ^ 12 = 4096 := rfl
    bv_omega
  · rw [show -(0x2000#64) = BitVec.allOnes 64 <<< 13 from by decide, ← BitVec.shiftLeft_ushiftRight]
    have := floor_ge (0x2000#64 - 1#64 + (next + base)) 13
    generalize (0x2000#64 - 1#64 + (next + base)) >>> 13 <<< 13 = R at *
    have : (2 : Nat) ^ 13 = 8192 := rfl
    bv_omega
  · rw [show -(0x4000#64) = BitVec.allOnes 64 <<< 14 from by decide, ← BitVec.shiftLeft_ushiftRight]
    have := floor_ge (0x4000#64 - 1#64 + (next + base)) 14
    generalize (0x4000#64 - 1#64 + (next + base)) >>> 14 <<< 14 = R at *
    have : (2 : Nat) ^ 14 = 16384 := rfl
    bv_omega
  · rw [show -(0x8000#64) = BitVec.allOnes 64 <<< 15 from by decide, ← BitVec.shiftLeft_ushiftRight]
    have := floor_ge (0x8000#64 - 1#64 + (next + base)) 15
    generalize (0x8000#64 - 1#64 + (next + base)) >>> 15 <<< 15 = R at *
    have : (2 : Nat) ^ 15 = 32768 := rfl
    bv_omega
  · rw [show -(0x10000#64) = BitVec.allOnes 64 <<< 16 from by decide,
      ← BitVec.shiftLeft_ushiftRight]
    have := floor_ge (0x10000#64 - 1#64 + (next + base)) 16
    generalize (0x10000#64 - 1#64 + (next + base)) >>> 16 <<< 16 = R at *
    have : (2 : Nat) ^ 16 = 65536 := rfl
    bv_omega

/-- **P1a, freshness** (reviewer-2 P3 note): a successful run's block starts at or after the old
bump offset and the new offset is strictly larger, so the blocks of a run are disjoint and never
reused (the pool is bump-only: `MAP_ANONYMOUS` zero-fill holds for fresh `.bss`).
NOT CITABLE: D2049 full-window witness OPEN, AllocSmallIn OPEN. -/
theorem run_fresh {size prot flags fd next base r n' : BitVec 64}
    (hb : base.toNat + Facts.v2PoolSize + 0x10000 < 2 ^ 64) (hn : next.toNat ≤ Facts.v2PoolSize)
    (h : run size prot flags fd next base = some (r, n')) :
    next.toNat + base.toNat ≤ r.toNat ∧ next.toNat < n'.toNat := by
  have hs := run_some (by omega) h
  have hg := startOf_ge size next base (by omega)
  unfold run at h
  split at h; · cases h
  rename_i h0
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have : size ≠ 0#64 := fun e => h0 (.inl e)
  have : 0 < size.toNat := by
    rcases Nat.eq_zero_or_pos size.toNat with e | e
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) this
    · exact e
  omega

/-- Non-vacuity witness for `run_some`: a one-page anonymous RW request at bump offset 0 succeeds,
at the pool base. -/
theorem run_witness :
    run 0x1000#64 3#64 0x22#64 0xffffffffffffffff#64 0#64 (BitVec.ofNat 64 Facts.v2PoolOff) =
      some ((BitVec.ofNat 64 Facts.v2PoolOff), 0x1000#64) := by decide

end CertiFFI.Programs.Signer.Runtime.PoolBump
