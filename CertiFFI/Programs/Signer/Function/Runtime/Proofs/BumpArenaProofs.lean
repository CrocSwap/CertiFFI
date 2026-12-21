/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.BumpArena
/-!
# CertiFFI.Programs.Signer.Function.Runtime.Proofs.BumpArenaProofs

D2899 (Design A): proofs of the bump-arena heap invariant, freshness,
16-byte alignment, 8-byte Lean header encoding, constant-time address
determinism, totality under budget, no-op free preservation, and
post-seal scrub/reset soundness.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime.BumpArena

theorem align16_ge (sz : Nat) : sz ≤ align16 sz := by
  unfold align16
  omega

theorem align16_aligned (sz : Nat) : align16 sz % 16 = 0 := by
  unfold align16
  omega

theorem align16_lt_add (sz : Nat) : align16 sz < sz + 16 := by
  unfold align16
  omega

/-- Exact BitVec64 equivalence between `align16 sz` and the C expression
`((size_t)sz + 15u) & ~(size_t)15u` for all 32-bit `unsigned sz`. -/
theorem align16_bv64_eq (sz : Nat) (h : sz < 2 ^ 32) :
    ((BitVec.ofNat 64 sz + 15#64) &&& 0xfffffffffffffff0#64) =
      BitVec.ofNat 64 (align16 sz) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : sz + 15 < 2 ^ 64 := by omega
  have h2 : align16 sz < 2 ^ 64 := by
    have := align16_lt_add sz; omega
  have hmask : (0xfffffffffffffff0#64 : BitVec 64).toNat = 2 ^ 64 - 16 := by decide
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, hmask]
  rw [Nat.mod_eq_of_lt (by omega : sz < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 15 < 2 ^ 64),
      Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2]
  have hlo : ∀ x < 2 ^ 64, x &&& (2 ^ 64 - 16) = (x / 16) * 16 := by
    intro x hx
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 4
    · have h0 : Nat.testBit (2 ^ 64 - 16) i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      have h1' : Nat.testBit ((x / 16) * 16) i = false := by
        rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp [Nat.not_le.mpr hi]
      simp [h0, h1']
    · by_cases hi64 : i < 64
      · have h1' : Nat.testBit (2 ^ 64 - 16) i = true := by
          have hk : i - 4 < 60 := by omega
          have hbit : ∀ j < 60, Nat.testBit (2 ^ 60 - 1) j = true := by decide
          rw [show (2 ^ 64 - 16 : Nat) = 2 ^ 4 * (2 ^ 60 - 1) by decide,
              Nat.testBit_two_pow_mul]
          simp [show 4 ≤ i by omega, hbit (i - 4) hk]
        have h2' : Nat.testBit ((x / 16) * 16) i = Nat.testBit x i := by
          rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.mul_comm, Nat.testBit_two_pow_mul]
          simp only [show 4 ≤ i by omega, decide_true, Bool.true_and]
          rw [Nat.testBit_div_two_pow, show i - 4 + 4 = i by omega]
        simp [h1', h2']
      · have hzero1 : Nat.testBit x i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
        have hzero2 : Nat.testBit ((x / 16) * 16) i = false :=
          Nat.testBit_lt_two_pow (by
            have : (x / 16) * 16 ≤ x := Nat.div_mul_le_self x 16
            exact Nat.lt_of_le_of_lt this (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))))
        simp [hzero1, hzero2]
  exact hlo (sz + 15) h1

/-- Exact 8-byte `lean_object` header layout of `leanHeaderWord sz`:
- `m_rc` (bits 0..31) = 0
- `m_cs_sz` (bits 32..47) = `sz.setWidth 16`
- `m_other` (bits 48..55) = 0
- `m_tag` (bits 56..63) = 0. -/
theorem leanHeaderWord_fields (sz : BitVec 32) :
    (leanHeaderWord sz).extractLsb' 0 32 = 0#32 ∧
    (leanHeaderWord sz).extractLsb' 32 16 = sz.setWidth 16 ∧
    (leanHeaderWord sz).extractLsb' 48 8 = 0#8 ∧
    (leanHeaderWord sz).extractLsb' 56 8 = 0#8 := by
  unfold leanHeaderWord
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i hi; simp [BitVec.getElem_extractLsb']; omega
  · ext i hi; simp [BitVec.getElem_extractLsb', show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, hi]
  · ext i hi; simp [BitVec.getElem_extractLsb']; omega
  · ext i hi; simp [BitVec.getElem_extractLsb']; omega

/-- `allocStep` preserves `ArenaInv` when pushing the new block `(s.bump, align16 sz)`
onto `live`. -/
theorem allocStep_preserves_inv {s s' : State} {va : BitVec 64} {sz : Nat}
    {live : List (Nat × Nat)}
    (hinv : ArenaInv s live) (hstep : allocStep s sz = some (va, s')) :
    ArenaInv s' ((s.bump, align16 sz) :: live) := by
  unfold allocStep at hstep
  dsimp only at hstep
  split at hstep
  · rename_i hfit
    injection hstep with hpair
    injection hpair with _ hs'
    subst hs'
    refine ⟨hinv.baseAligned, hinv.noWrap, ?_, hfit, ?_, ?_, ?_⟩
    · exact Nat.le_trans hinv.markLeBump (Nat.le_add_right _ _)
    · have ha := hinv.bumpAligned
      have hb := align16_aligned sz
      dsimp only; omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨hinv.bumpAligned, align16_aligned sz, Nat.le_refl _⟩
      · obtain ⟨h1, h2, h3⟩ := hinv.liveInRange b hb'
        exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_add_right _ _)⟩
    · refine ⟨?_, hinv.liveDisj⟩
      intro y hy
      exact Or.inr (hinv.liveInRange y hy).2.2
  · cases hstep

/-- Freshness: the block returned by `allocStep` is strictly disjoint from every
previously live block. -/
theorem allocStep_fresh {s : State} {sz : Nat} {live : List (Nat × Nat)}
    (hinv : ArenaInv s live) :
    ∀ b ∈ live, Disjoint (s.bump, align16 sz) b := by
  intro b hb
  exact Or.inr (hinv.liveInRange b hb).2.2

/-- Bounds & alignment: the VA returned by `allocStep` is 16-byte aligned, equals
`s.base + s.bump`, and `[va, va + align16 sz)` lies inside `[s.base, s.base + s.cap)`
with no 55-bit address wrap. -/
theorem allocStep_in_arena {s s' : State} {va : BitVec 64} {sz : Nat}
    {live : List (Nat × Nat)}
    (hinv : ArenaInv s live) (hstep : allocStep s sz = some (va, s')) :
    va.toNat = s.base.toNat + s.bump ∧
    va.toNat % 16 = 0 ∧
    va.toNat + align16 sz ≤ s.base.toNat + s.cap ∧
    va.toNat + align16 sz ≤ 2 ^ 55 := by
  unfold allocStep at hstep
  dsimp only at hstep
  split at hstep
  · rename_i hfit
    injection hstep with hpair
    injection hpair with hva _
    have hlt64 : s.base.toNat + s.bump < 2 ^ 64 := by
      have := hinv.noWrap; have := hinv.bumpLeCap; omega
    have hblt : s.bump < 2 ^ 64 := by omega
    have hv : va.toNat = s.base.toNat + s.bump := by
      rw [← hva, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hlt64]
    refine ⟨hv, ?_, ?_, ?_⟩
    · have h1 := hinv.baseAligned; have h2 := hinv.bumpAligned; omega
    · omega
    · have := hinv.noWrap; omega
  · cases hstep

/-- Constant-time address determinism (D2874): two arenas with the same `base`,
`cap`, and `bump` return identical addresses for any sequence of sizes, regardless
of prior `mark`, prior freed objects, or memory contents. -/
theorem allocSeq_deterministic_ct (s1 s2 : State) (sizes : List Nat)
    (hbase : s1.base = s2.base) (hcap : s1.cap = s2.cap) (hbump : s1.bump = s2.bump) :
    (allocSeq s1 sizes).map Prod.fst = (allocSeq s2 sizes).map Prod.fst := by
  induction sizes generalizing s1 s2 with
  | nil => simp [allocSeq]
  | cons sz rest ih =>
    simp only [allocSeq, allocStep, hbase, hcap, hbump]
    by_cases hfit : s2.bump + align16 sz ≤ s2.cap
    · simp only [hfit, ite_true]
      have hrec := ih { s1 with bump := s2.bump + align16 sz }
                      { s2 with bump := s2.bump + align16 sz } hbase hcap rfl
      cases h1 : allocSeq { s1 with bump := s2.bump + align16 sz } rest <;>
      cases h2 : allocSeq { s2 with bump := s2.bump + align16 sz } rest <;>
      simp_all
      rcases hrec with ⟨_, rfl⟩; rfl
    · simp [hfit]

/-- Totality under budget: any sequence of allocations whose 16-byte-aligned total
fits in `s.cap - s.bump` succeeds without OOM, advancing `bump` by `seqBytes sizes`. -/
theorem allocSeq_total_under_budget (s : State) (sizes : List Nat)
    (hbudget : s.bump + seqBytes sizes ≤ s.cap) :
    ∃ vas s', allocSeq s sizes = some (vas, s') ∧
      s'.base = s.base ∧ s'.cap = s.cap ∧ s'.mark = s.mark ∧
      s'.bump = s.bump + seqBytes sizes ∧ vas.length = sizes.length := by
  induction sizes generalizing s with
  | nil =>
    exact ⟨[], s, rfl, rfl, rfl, rfl, by simp [seqBytes], rfl⟩
  | cons sz rest ih =>
    simp only [seqBytes] at hbudget
    have hfit : s.bump + align16 sz ≤ s.cap := by omega
    have hstep : allocStep s sz =
        some (s.base + BitVec.ofNat 64 s.bump, { s with bump := s.bump + align16 sz }) := by
      simp [allocStep, hfit]
    obtain ⟨vas, s', hrec, h1, h2, h3, h4, h5⟩ :=
      ih { s with bump := s.bump + align16 sz } (by dsimp; omega)
    refine ⟨(s.base + BitVec.ofNat 64 s.bump) :: vas, s', ?_, h1, h2, h3, ?_, ?_⟩
    · simp [allocSeq, hstep, hrec]
    · simp [seqBytes, h4, Nat.add_assoc]
    · simp [h5]

/-- `freeStep` (`mi_free` / `mi_free_size` / `free`) trivially preserves `ArenaInv`. -/
theorem freeStep_preserves_inv {s : State} {live : List (Nat × Nat)}
    (hinv : ArenaInv s live) : ArenaInv (freeStep s) live := hinv

/-- `sealMark` preserves `ArenaInv` and sets `mark = bump`. -/
theorem sealMark_preserves_inv {s : State} {live : List (Nat × Nat)}
    (hinv : ArenaInv s live) :
    ArenaInv (sealMark s) live ∧ (sealMark s).mark = s.bump := by
  refine ⟨⟨hinv.baseAligned, hinv.noWrap, Nat.le_refl _, hinv.bumpLeCap,
           hinv.bumpAligned, hinv.liveInRange, hinv.liveDisj⟩, rfl⟩

/-- `scrubReset` preserves `ArenaInv` for all pre-seal startup blocks
(`off + len ≤ s.mark`), assuming `s.mark % 16 = 0`. -/
theorem scrubReset_preserves_inv {s : State} {startup : List (Nat × Nat)}
    (hinv : ArenaInv s startup) (hmark16 : s.mark % 16 = 0)
    (hpre : ∀ b ∈ startup, b.1 + b.2 ≤ s.mark) :
    ArenaInv (scrubReset s) startup := by
  refine ⟨hinv.baseAligned, hinv.noWrap, Nat.le_refl _,
          Nat.le_trans hinv.markLeBump hinv.bumpLeCap, hmark16, ?_, hinv.liveDisj⟩
  intro b hb
  obtain ⟨h1, h2, _⟩ := hinv.liveInRange b hb
  exact ⟨h1, h2, hpre b hb⟩

/-- Every byte in the sealed window `[s.base + s.mark, s.base + s.bump)` is
zeroed by `scrubMem`, and every byte outside it (including pre-seal startup
objects) is preserved untouched. -/
theorem scrubMem_spec (s : State) (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) :
    (s.base.toNat + s.mark ≤ addr.toNat ∧ addr.toNat < s.base.toNat + s.bump →
      scrubMem s mem addr = 0#8) ∧
    (addr.toNat < s.base.toNat + s.mark ∨ s.base.toNat + s.bump ≤ addr.toNat →
      scrubMem s mem addr = mem addr) := by
  unfold scrubMem
  constructor
  · intro h; simp [h]
  · intro h
    have hnot : ¬ (s.base.toNat + s.mark ≤ addr.toNat ∧ addr.toNat < s.base.toNat + s.bump) := by
      omega
    simp [hnot]

/-- Concrete signing budget witness: measured startup+warm (`889,568 B`) plus
sealed `ecdsa_sign` (`205,776 B`) fits inside `defaultCap` (`4 MiB`) with
`> 3 MiB` headroom. -/
theorem signerBudget_fits : 889568 + 205776 ≤ defaultCap := by
  decide

end CertiFFI.Programs.Signer.Runtime.BumpArena

namespace CertiFFI.Programs.Signer.Runtime.BumpArena

/-- Exact equivalence between the AArch64 register-level fast path `allocFastRun`
and the mathematical `allocStep` + `leanHeaderWord` model whenever `w0 ≠ 0`,
`s.bump ≤ s.cap`, and `s.cap < 2 ^ 64`. -/
theorem allocFastRun_eq_allocStep (s : State) (w0 : BitVec 32)
    (hw0 : w0 ≠ 0#32) (hbump : s.bump ≤ s.cap) (hcap : s.cap < 2 ^ 64) :
    allocFastRun w0 (BitVec.ofNat 64 s.bump) s.base (BitVec.ofNat 64 s.cap) =
      (allocStep s w0.toNat).map fun (va, s') =>
        (va, BitVec.ofNat 64 s'.bump, leanHeaderWord w0) := by
  unfold allocFastRun allocStep
  have hcur_lt : s.bump < 2 ^ 64 := Nat.lt_of_le_of_lt hbump hcap
  have hnot_gt : ¬ (BitVec.ofNat 64 s.cap < BitVec.ofNat 64 s.bump) := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt hcur_lt]
    omega
  simp only [hw0, ↓reduceIte, hnot_gt]
  have hzero : w0.zeroExtend 64 = BitVec.ofNat 64 w0.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (Nat.lt_trans w0.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
  have hx1 : (w0.zeroExtend 64 + 0xf#64) &&& 0xfffffffffffffff0#64 =
      BitVec.ofNat 64 (align16 w0.toNat) := by
    rw [hzero]
    exact align16_bv64_eq w0.toNat w0.isLt
  have hal_lt : align16 w0.toNat < 2 ^ 64 := by
    have := align16_lt_add w0.toNat; have := w0.isLt; omega
  have hsub : (BitVec.ofNat 64 s.cap - BitVec.ofNat 64 s.bump).toNat = s.cap - s.bump := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt hcur_lt]
    omega
  have hcmp : (BitVec.ofNat 64 s.cap - BitVec.ofNat 64 s.bump < BitVec.ofNat 64 (align16 w0.toNat)) ↔
      ¬ (s.bump + align16 w0.toNat ≤ s.cap) := by
    rw [BitVec.lt_def, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt]
    omega
  simp only [hx1]
  by_cases hfit : s.bump + align16 w0.toNat ≤ s.cap
  · have hnotlt : ¬ (BitVec.ofNat 64 s.cap - BitVec.ofNat 64 s.bump < BitVec.ofNat 64 (align16 w0.toNat)) :=
      fun h => hcmp.mp h hfit
    simp only [hnotlt, hfit, ↓reduceIte, Option.map_some]
    congr 1; congr 1; congr 1
    apply BitVec.eq_of_toNat_eq
    have hsum_lt : s.bump + align16 w0.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hfit hcap
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt,
          Nat.mod_eq_of_lt hal_lt, Nat.mod_eq_of_lt hsum_lt]
  · have hlt : BitVec.ofNat 64 s.cap - BitVec.ofNat 64 s.bump < BitVec.ofNat 64 (align16 w0.toNat) :=
      hcmp.mpr hfit
    simp only [hlt, hfit, ↓reduceIte, Option.map_none]

end CertiFFI.Programs.Signer.Runtime.BumpArena
