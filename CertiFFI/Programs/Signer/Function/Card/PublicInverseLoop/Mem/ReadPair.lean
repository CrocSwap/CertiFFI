/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.ByteView
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem.Frame
public import CertiFFI.Card.Bridge.ModelIface.Core.Interface.Model
public import CertiFFI.Card.Rules.Release.Export.SvebRegForm

/-!
# `PublicInverseLoop.Mem.ReadPair` (D2608 Lane M, M3 — `P13` `LoadStore.LdpOffset`)

Generic paired-load (`LdpOffset`, 45 sites in `PublicInverse_loop`) byte-view specification,
determinism, 2-span 4 KiB page-boundary lemmas, exact `writeX64` register update (explicitly
supporting the 5 legal `Rt2 = Rn` sites while guarding `Rt ≠ Rt2`), stack/epilogue
specializations, two-run public-bit preservation, and negative controls.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem
open CertiFFI.Card
open IsaWitness.Forms.Impl.Forms.AddSubShift (writeX64)
set_option autoImplicit false

/-- Byte-view specification of a 64-bit `LdpOffset` reading `lo` at `[va, va + 8)` and
`hi` at `[va + 8, va + 16)`. -/
def ReadsPair64 (V : BitVec 64 → Option (BitVec 8)) (va lo hi : BitVec 64) : Prop :=
  ByteView.Reads V va lo ∧ ByteView.Reads V (va + 8#64) hi

/-- Byte-level determinism for any 64-bit `ByteView.Reads`. -/
theorem reads64_unique {V : BitVec 64 → Option (BitVec 8)} {va v1 v2 : BitVec 64}
    (h1 : ByteView.Reads V va v1) (h2 : ByteView.Reads V va v2) : v1 = v2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 64 / 8 := by omega
  have hb1 := h1 (i / 8) hj
  have hb2 := h2 (i / 8) hj
  have hbyte : v1.extractLsb' (8 * (i / 8)) 8 = v2.extractLsb' (8 * (i / 8)) 8 :=
    Option.some.inj (hb1.symm.trans hb2)
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbyte
  simp only [BitVec.getLsbD_extractLsb'] at hbit
  have hlt : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have heq : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  simp only [hlt, decide_true, Bool.true_and, heq] at hbit
  exact hbit

theorem readsPair64_unique {V : BitVec 64 → Option (BitVec 8)} {va lo1 hi1 lo2 hi2 : BitVec 64}
    (h1 : ReadsPair64 V va lo1 hi1) (h2 : ReadsPair64 V va lo2 hi2) :
    lo1 = lo2 ∧ hi1 = hi2 :=
  ⟨reads64_unique h1.1 h2.1, reads64_unique h1.2 h2.2⟩

/-- Little-endian byte extractor for a 64-bit value. -/
def le64 (v : BitVec 64) (i : Nat) : BitVec 8 :=
  v.extractLsb' (8 * i) 8

/-- Writing `lo` at `va` (8 bytes) and then `hi` at `va + 8` (8 bytes) satisfies `ReadsPair64`. -/
theorem readsPair64_wrBytes_pair (V : BitVec 64 → Option (BitVec 8)) (va lo hi : BitVec 64) :
    ReadsPair64 (wrBytes (wrBytes V va 8 (le64 lo)) (va + 8#64) 8 (le64 hi)) va lo hi := by
  constructor
  · intro j hj
    have hj8 : j < 8 := by omega
    rw [wrBytes_eq_of_disjoint]
    · exact wrBytes_hit V va (le64 lo) hj8 (by decide)
    · intro i hi
      bv_omega
  · intro j hj
    have hj8 : j < 8 := by omega
    exact wrBytes_hit (wrBytes V va 8 (le64 lo)) (va + 8#64) (le64 hi) hj8 (by decide)

/-- Any write disjoint from `[va, va + 16)` preserves `ReadsPair64 V va lo hi`. -/
theorem readsPair64_wrBytes_pres (V : BitVec 64 → Option (BitVec 8))
    {p va lo hi : BitVec 64} {n : Nat} (f : Nat → BitVec 8)
    (h : ReadsPair64 V va lo hi)
    (hdisj : ∀ j < 16, ∀ i < n, va + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 i) :
    ReadsPair64 (wrBytes V p n f) va lo hi := by
  constructor
  · intro j hj
    rw [wrBytes_eq_of_disjoint]
    · exact h.1 j hj
    · intro i hi
      exact hdisj j (by omega) i hi
  · intro j hj
    rw [wrBytes_eq_of_disjoint]
    · exact h.2 j hj
    · intro i hi
      have heq : (va + 8#64) + BitVec.ofNat 64 j = va + BitVec.ofNat 64 (8 + j) := by bv_omega
      rw [heq]
      exact hdisj (8 + j) (by omega) i hi

/-! ## Page-Boundary Lemmas for `LdpOffset` -/

/-- For any 8-byte aligned base `va`, each 8-byte half of `LdpOffset` stays in a single 4 KiB page. -/
theorem ldp_halves_samePage4k {va : BitVec 64} (hal : va.toNat % 8 = 0) :
    (∀ i < 8, samePage4k va (va + BitVec.ofNat 64 i)) ∧
    (∀ i < 8, samePage4k (va + 8#64) ((va + 8#64) + BitVec.ofNat 64 i)) := by
  constructor
  · intro i hi
    have hnw : va.toNat + i < 2 ^ 64 := by bv_omega
    exact samePage4k_of_aligned (by decide) ⟨512, by decide⟩ hal hi hnw
  · intro i hi
    have hal2 : (va + 8#64).toNat % 8 = 0 := by bv_omega
    have hnw2 : (va + 8#64).toNat + i < 2 ^ 64 := by bv_omega
    exact samePage4k_of_aligned (by decide) ⟨512, by decide⟩ hal2 hi hnw2

/-- For any 16-byte aligned base `va` (all `sp`-relative `ldp`s in `PublicInverse_loop`),
the entire 16-byte pair stays in a single 4 KiB page. -/
theorem ldp_pair_samePage4k {va : BitVec 64} {i : Nat}
    (hal : va.toNat % 16 = 0) (hi : i < 16) :
    samePage4k va (va + BitVec.ofNat 64 i) := by
  have hnw : va.toNat + i < 2 ^ 64 := by bv_omega
  exact samePage4k_of_aligned (by decide) ⟨256, by decide⟩ hal hi hnw

/-! ## Stack & Epilogue Specializations -/

/-- All 6 epilogue callee-save `ldp` sites (`off ∈ {64, 80, 96, 112, 128, 144}`) are 16-byte
aligned and read strictly inside `InCalleeSaveRegion sp0`. -/
theorem calleeSave_ldp_aligned_inRegion {sp0 : BitVec 64} {off : Nat}
    (hf : FrameOk sp0) (hoff16 : off % 16 = 0) (hlo : 64 ≤ off) (hhi : off + 16 ≤ 160) :
    (spFrame sp0 + BitVec.ofNat 64 off).toNat % 16 = 0 ∧
    ∀ i < 16, InCalleeSaveRegion sp0 ((spFrame sp0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) := by
  constructor
  · have hsp := spFrame_align16 hf
    have hspn := spFrame_toNat hf
    rcases hf with ⟨_, _, hcap⟩
    bv_omega
  · intro i hi
    exact calleeSave_slot_inRegion hlo hhi hi

/-- Both `ldp [x29, #-24]` sites read 8-byte aligned `[spFrame + 40, spFrame + 56)` inside
`InFpSpillRegion sp0`. -/
theorem fpSpill_ldp_neg24_aligned_inRegion {sp0 : BitVec 64} (hf : FrameOk sp0) :
    (fpFrame sp0 + (-24#64)).toNat % 8 = 0 ∧
    ∀ i < 16, InFpSpillRegion sp0 ((fpFrame sp0 + (-24#64)) + BitVec.ofNat 64 i) := by
  constructor
  · rw [fpSpill_neg24_eq]
    have hsp := spFrame_align16 hf
    have hspn := spFrame_toNat hf
    rcases hf with ⟨_, _, hcap⟩
    bv_omega
  · intro i hi
    exact fpSpill_neg24_inRegion (by decide) hi

/-! ## Exact GPR Update (`writeX64`) Including `Rt2 = Rn` Support -/

/-- Post-load GPR update for 64-bit `LdpOffset`: writes `lo` to `rt`, then `hi` to `rt2`. -/
def ldpGprUpdate (rt rt2 : BitVec 5) (lo hi : BitVec 64) (r : ArmFull.Regs) : ArmFull.Regs :=
  writeX64 rt2 hi (writeX64 rt lo r)

theorem writeX64_gpr_eq {rt : BitVec 5} (hrt : rt.toNat < 31) (v : BitVec 64) (r : ArmFull.Regs) :
    (writeX64 rt v r).gpr[rt.toNat]'hrt = v := by
  unfold writeX64
  have hne : rt.toNat ≠ 31 := by omega
  simp [hne]

theorem writeX64_gpr_ne {rt : BitVec 5} {k : Fin 31} (hne : k.val ≠ rt.toNat)
    (v : BitVec 64) (r : ArmFull.Regs) :
    (writeX64 rt v r).gpr[k.val]'k.isLt = r.gpr[k.val]'k.isLt := by
  unfold writeX64
  split
  · rfl
  · simp [show rt.toNat ≠ k.val by omega]

theorem writeX64_sp (rt : BitVec 5) (v : BitVec 64) (r : ArmFull.Regs) :
    (writeX64 rt v r).SP_EL0 = r.SP_EL0 := by
  unfold writeX64; split <;> rfl

theorem writeX64_pstate (rt : BitVec 5) (v : BitVec 64) (r : ArmFull.Regs) :
    (writeX64 rt v r).PSTATE = r.PSTATE := by
  unfold writeX64; split <;> rfl

theorem ldpGprUpdate_rt {rt rt2 : BitVec 5} (hneq : rt ≠ rt2) (hrt : rt.toNat < 31)
    (lo hi : BitVec 64) (r : ArmFull.Regs) :
    (ldpGprUpdate rt rt2 lo hi r).gpr[rt.toNat]'hrt = lo := by
  unfold ldpGprUpdate
  have hval : rt.toNat ≠ rt2.toNat := fun h => hneq (BitVec.eq_of_toNat_eq h)
  rw [writeX64_gpr_ne (k := ⟨rt.toNat, hrt⟩) hval]
  exact writeX64_gpr_eq hrt lo r

theorem ldpGprUpdate_rt2 {rt rt2 : BitVec 5} (hrt2 : rt2.toNat < 31)
    (lo hi : BitVec 64) (r : ArmFull.Regs) :
    (ldpGprUpdate rt rt2 lo hi r).gpr[rt2.toNat]'hrt2 = hi := by
  unfold ldpGprUpdate
  exact writeX64_gpr_eq hrt2 hi _

theorem ldpGprUpdate_other {rt rt2 : BitVec 5} {k : Fin 31}
    (h1 : k.val ≠ rt.toNat) (h2 : k.val ≠ rt2.toNat)
    (lo hi : BitVec 64) (r : ArmFull.Regs) :
    (ldpGprUpdate rt rt2 lo hi r).gpr[k.val]'k.isLt = r.gpr[k.val]'k.isLt := by
  unfold ldpGprUpdate
  rw [writeX64_gpr_ne h2, writeX64_gpr_ne h1]

theorem ldpGprUpdate_sp (rt rt2 : BitVec 5) (lo hi : BitVec 64) (r : ArmFull.Regs) :
    (ldpGprUpdate rt rt2 lo hi r).SP_EL0 = r.SP_EL0 := by
  unfold ldpGprUpdate
  rw [writeX64_sp, writeX64_sp]

theorem ldpGprUpdate_pstate (rt rt2 : BitVec 5) (lo hi : BitVec 64) (r : ArmFull.Regs) :
    (ldpGprUpdate rt rt2 lo hi r).PSTATE = r.PSTATE := by
  unfold ldpGprUpdate
  rw [writeX64_pstate, writeX64_pstate]

/-- Explicit `Rt2 = Rn` theorem covering the 5 `ldp xA, xB, [xB, #off]` sites in `PublicInverse_loop`:
when `rt ≠ rn` and `rt2 = rn`, both `lo` and `hi` (loaded using the pre-state `rn`) land in `rt`
and `rn` respectively without clobbering `lo`. -/
theorem ldpGprUpdate_rt2_eq_rn {rt rn : BitVec 5} (hneq : rt ≠ rn)
    (hrt : rt.toNat < 31) (hrn : rn.toNat < 31)
    (lo hi : BitVec 64) (r : ArmFull.Regs) :
    (ldpGprUpdate rt rn lo hi r).gpr[rt.toNat]'hrt = lo ∧
    (ldpGprUpdate rt rn lo hi r).gpr[rn.toNat]'hrn = hi :=
  ⟨ldpGprUpdate_rt hneq hrt lo hi r, ldpGprUpdate_rt2 hrn lo hi r⟩

/-! ## Two-Run Public-Bit Agreement Preservation (B/T `PublicBits` Compatible) -/

/-- Generic two-run bit-agreement preservation for `ldpGprUpdate`:
any bit `(k, j)` that stays public in `pub'` agrees in the post-states provided `pub'`
only retains `rt` when `lo = lo'` and only retains `rt2` when `hi = hi'`. -/
theorem ldpGprUpdate_preserves_bitAgree
    {rt rt2 : BitVec 5} (hneq : rt ≠ rt2)
    {lo hi lo' hi' : BitVec 64} {r r' : ArmFull.Regs}
    {pub pub' : Fin 31 → Nat → Prop}
    (hpre : ∀ (k : Fin 31) (j : Nat), j < 64 → pub k j → r.gpr[k].getLsbD j = r'.gpr[k].getLsbD j)
    (hkeep : ∀ (k : Fin 31) (j : Nat), j < 64 → pub' k j →
      (k.val = rt.toNat → lo.getLsbD j = lo'.getLsbD j) ∧
      (k.val = rt2.toNat → hi.getLsbD j = hi'.getLsbD j) ∧
      (k.val ≠ rt.toNat → k.val ≠ rt2.toNat → pub k j)) :
    ∀ (k : Fin 31) (j : Nat), j < 64 → pub' k j →
      (ldpGprUpdate rt rt2 lo hi r).gpr[k].getLsbD j =
      (ldpGprUpdate rt rt2 lo' hi' r').gpr[k].getLsbD j := by
  intro k j hj hp'
  obtain ⟨hrt, hrt2, hoth⟩ := hkeep k j hj hp'
  by_cases h1 : k.val = rt.toNat
  · have hlt : rt.toNat < 31 := h1 ▸ k.isLt
    have hkeq : k = ⟨rt.toNat, hlt⟩ := Fin.ext h1
    subst hkeq
    have hl := ldpGprUpdate_rt hneq hlt lo hi r
    have hr := ldpGprUpdate_rt hneq hlt lo' hi' r'
    change ((ldpGprUpdate rt rt2 lo hi r).gpr[rt.toNat]'hlt).getLsbD j =
           ((ldpGprUpdate rt rt2 lo' hi' r').gpr[rt.toNat]'hlt).getLsbD j
    rw [hl, hr]
    exact hrt rfl
  · by_cases h2 : k.val = rt2.toNat
    · have hlt : rt2.toNat < 31 := h2 ▸ k.isLt
      have hkeq : k = ⟨rt2.toNat, hlt⟩ := Fin.ext h2
      subst hkeq
      have hl := ldpGprUpdate_rt2 (rt := rt) hlt lo hi r
      have hr := ldpGprUpdate_rt2 (rt := rt) hlt lo' hi' r'
      change ((ldpGprUpdate rt rt2 lo hi r).gpr[rt2.toNat]'hlt).getLsbD j =
             ((ldpGprUpdate rt rt2 lo' hi' r').gpr[rt2.toNat]'hlt).getLsbD j
      rw [hl, hr]
      exact hrt2 rfl
    · have hl := ldpGprUpdate_other h1 h2 lo hi r
      have hr := ldpGprUpdate_other h1 h2 lo' hi' r'
      change ((ldpGprUpdate rt rt2 lo hi r).gpr[k.val]'k.isLt).getLsbD j =
             ((ldpGprUpdate rt rt2 lo' hi' r').gpr[k.val]'k.isLt).getLsbD j
      rw [hl, hr]
      exact hpre k j hj (hoth h1 h2)

/-! ## Positive Occupancy & Negative Controls -/

/-- Positive occupancy: writing a concrete pair `(0x1122334455667788, 0x99aabbccddeeff00)`
at `0x10000` satisfies `ReadsPair64`. -/
theorem readsPair64_witness :
    ReadsPair64
      (wrBytes (wrBytes (fun _ => none) 0x10000#64 8 (le64 0x1122334455667788#64))
        (0x10000#64 + 8#64) 8 (le64 0x99aabbccddeeff00#64))
      0x10000#64 0x1122334455667788#64 0x99aabbccddeeff00#64 :=
  readsPair64_wrBytes_pair _ _ _ _

/-- Negative control 1: if the first 8-byte span is mapped but the second 8-byte span is unmapped
(`none` at `va + 8`), `ReadsPair64` is refuted. -/
theorem ldp_second_span_unmapped_refuted (lo hi : BitVec 64) :
    ¬ ReadsPair64 (wrBytes (fun _ => none) 0x10000#64 8 (le64 lo)) 0x10000#64 lo hi := by
  intro ⟨_, hhi⟩
  have h0 := hhi 0 (by decide)
  rw [BitVec.add_zero] at h0
  have hmiss : wrBytes (fun _ => none) 0x10000#64 8 (le64 lo) (0x10000#64 + 8#64) = none := by
    apply wrBytes_eq_of_disjoint
    intro i hi
    bv_omega
  rw [hmiss] at h0
  cases h0

/-- Negative control 2: aliasing `Rt = Rt2 = 1#5` with `lo = 1#64 ≠ hi = 2#64` clobbers `lo`. -/
theorem ldp_same_rt_clobbers_lo (r : ArmFull.Regs) :
    (ldpGprUpdate 1#5 1#5 1#64 2#64 r).gpr[1]'(by decide) ≠ 1#64 := by
  have h := ldpGprUpdate_rt2 (rt := 1#5) (rt2 := 1#5) (by decide) 1#64 2#64 r
  change (ldpGprUpdate 1#5 1#5 1#64 2#64 r).gpr[(1#5).toNat]'(by decide) ≠ 1#64
  rw [h]
  decide

/-- Countercontrol (V review `9d74`): at valid `FrameOk 0x1070#64`, `spFrame = 0xfd0` and
`x29 - 24 = 0xff8`, so `ldp [x29, #-24]` crosses the 4 KiB page boundary between its first
8-byte half (`[0xff8, 0x1000)`) and its second 8-byte half (`[0x1000, 0x1008)`). Each 8-byte
half stays within one page (`ldp_halves_samePage4k`), but the 16-byte pair does NOT. -/
theorem ldp_neg24_page_cross_countercontrol :
    FrameOk 0x1070#64 ∧
    fpFrame 0x1070#64 + (-24#64) = 0xff8#64 ∧
    ¬ samePage4k (fpFrame 0x1070#64 + (-24#64)) ((fpFrame 0x1070#64 + (-24#64)) + 8#64) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · unfold fpFrame spFrame; decide
  · unfold samePage4k fpFrame spFrame; decide

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem
