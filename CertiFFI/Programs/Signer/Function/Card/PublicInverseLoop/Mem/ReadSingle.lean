/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.ByteView
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem.Frame
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem.ReadPair
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.Inventory

/-!
# `PublicInverseLoop.Mem.ReadSingle` (D2608 Lane M, M4 — `P14` `LdrImmU`, `P15` `LdrhImmU`, `P16` `Ldur`)

Generic single-load byte-view specifications, determinism, zero-extension lemmas (16-bit `ldrh`,
32-bit `ldr w`/`ldur w`, 64-bit `ldr x`/`ldur x`), stack/heap alignment and 4 KiB page-boundary
lemmas, exact `writeX64` register updates, two-run public-bit preservation, and negative controls.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem
open CertiFFI.Card
open IsaWitness.Forms.Impl.Forms.AddSubShift (writeX64)
set_option autoImplicit false

/-! ## Little-Endian Extractors, Determinism & Byte-View Framing -/

/-- Little-endian byte extractor for a 16-bit value (`ldrh`). -/
def le16 (v : BitVec 16) (i : Nat) : BitVec 8 :=
  v.extractLsb' (8 * i) 8

/-- Little-endian byte extractor for a 32-bit value (`ldr w` / `ldur w`). -/
def le32 (v : BitVec 32) (i : Nat) : BitVec 8 :=
  v.extractLsb' (8 * i) 8

theorem reads16_unique {V : BitVec 64 → Option (BitVec 8)} {va : BitVec 64} {v1 v2 : BitVec 16}
    (h1 : ByteView.Reads V va v1) (h2 : ByteView.Reads V va v2) : v1 = v2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 16 / 8 := by omega
  have hbyte : v1.extractLsb' (8 * (i / 8)) 8 = v2.extractLsb' (8 * (i / 8)) 8 :=
    Option.some.inj ((h1 (i / 8) hj).symm.trans (h2 (i / 8) hj))
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbyte
  simp only [BitVec.getLsbD_extractLsb'] at hbit
  have hlt : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have heq : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  simp only [hlt, decide_true, Bool.true_and, heq] at hbit
  exact hbit

theorem reads32_unique {V : BitVec 64 → Option (BitVec 8)} {va : BitVec 64} {v1 v2 : BitVec 32}
    (h1 : ByteView.Reads V va v1) (h2 : ByteView.Reads V va v2) : v1 = v2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 32 / 8 := by omega
  have hbyte : v1.extractLsb' (8 * (i / 8)) 8 = v2.extractLsb' (8 * (i / 8)) 8 :=
    Option.some.inj ((h1 (i / 8) hj).symm.trans (h2 (i / 8) hj))
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbyte
  simp only [BitVec.getLsbD_extractLsb'] at hbit
  have hlt : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have heq : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  simp only [hlt, decide_true, Bool.true_and, heq] at hbit
  exact hbit

theorem reads16_wrBytes_hit (V : BitVec 64 → Option (BitVec 8)) (va : BitVec 64) (v : BitVec 16) :
    ByteView.Reads (wrBytes V va 2 (le16 v)) va v := by
  intro j hj
  exact wrBytes_hit V va (le16 v) (by omega) (by decide)

theorem reads32_wrBytes_hit (V : BitVec 64 → Option (BitVec 8)) (va : BitVec 64) (v : BitVec 32) :
    ByteView.Reads (wrBytes V va 4 (le32 v)) va v := by
  intro j hj
  exact wrBytes_hit V va (le32 v) (by omega) (by decide)

theorem reads64_wrBytes_hit (V : BitVec 64 → Option (BitVec 8)) (va : BitVec 64) (v : BitVec 64) :
    ByteView.Reads (wrBytes V va 8 (le64 v)) va v := by
  intro j hj
  exact wrBytes_hit V va (le64 v) (by omega) (by decide)

/-- Any write disjoint from `[va, va + m / 8)` preserves `ByteView.Reads V va v`. -/
theorem reads_wrBytes_pres (V : BitVec 64 → Option (BitVec 8))
    {p va : BitVec 64} {n m : Nat} {v : BitVec m} (f : Nat → BitVec 8)
    (h : ByteView.Reads V va v)
    (hdisj : ∀ j < m / 8, ∀ i < n, va + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 i) :
    ByteView.Reads (wrBytes V p n f) va v := by
  intro j hj
  rw [wrBytes_eq_of_disjoint]
  · exact h j hj
  · intro i hi
    exact hdisj j hj i hi

/-! ## Zero-Extension Semantics (`ldrh` 16→64 and `ldr w`/`ldur w` 32→64) -/

/-- Zero-extension of a 16-bit loaded halfword (`ldrh`) to a 64-bit GPR value. -/
def zext16 (v : BitVec 16) : BitVec 64 := v.zeroExtend 64

/-- Zero-extension of a 32-bit loaded word (`ldr w` / `ldur w`) to a 64-bit GPR value. -/
def zext32 (v : BitVec 32) : BitVec 64 := v.zeroExtend 64

theorem zext16_hi_zero (v : BitVec 16) {j : Nat} (hj : 16 ≤ j) :
    (zext16 v).getLsbD j = false := by
  unfold zext16
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases h64 : j < 64
  · simp only [h64, decide_true, Bool.true_and, BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hj))
  · simp [h64]

theorem zext32_hi_zero (v : BitVec 32) {j : Nat} (hj : 32 ≤ j) :
    (zext32 v).getLsbD j = false := by
  unfold zext32
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases h64 : j < 64
  · simp only [h64, decide_true, Bool.true_and, BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hj))
  · simp [h64]

theorem zext16_toNat_lt (v : BitVec 16) : (zext16 v).toNat < 2 ^ 16 := by
  unfold zext16
  bv_omega

theorem zext32_toNat_lt (v : BitVec 32) : (zext32 v).toNat < 2 ^ 32 := by
  unfold zext32
  bv_omega

/-! ## Single-Load GPR Update & Two-Run Public-Bit Preservation -/

/-- Post-load GPR update for single loads (`LdrImmU`, `LdrhImmU`, `Ldur`). -/
def loadSingleGprUpdate (rt : BitVec 5) (v : BitVec 64) (r : ArmFull.Regs) : ArmFull.Regs :=
  writeX64 rt v r

theorem loadSingleGprUpdate_preserves_bitAgree
    {rt : BitVec 5} {v v' : BitVec 64} {r r' : ArmFull.Regs}
    {pub pub' : Fin 31 → Nat → Prop}
    (hpre : ∀ (k : Fin 31) (j : Nat), j < 64 → pub k j → r.gpr[k].getLsbD j = r'.gpr[k].getLsbD j)
    (hkeep : ∀ (k : Fin 31) (j : Nat), j < 64 → pub' k j →
      (k.val = rt.toNat → v.getLsbD j = v'.getLsbD j) ∧
      (k.val ≠ rt.toNat → pub k j)) :
    ∀ (k : Fin 31) (j : Nat), j < 64 → pub' k j →
      (loadSingleGprUpdate rt v r).gpr[k].getLsbD j =
      (loadSingleGprUpdate rt v' r').gpr[k].getLsbD j := by
  intro k j hj hp'
  obtain ⟨hrt, hoth⟩ := hkeep k j hj hp'
  by_cases h1 : k.val = rt.toNat
  · have hlt : rt.toNat < 31 := h1 ▸ k.isLt
    have hkeq : k = ⟨rt.toNat, hlt⟩ := Fin.ext h1
    subst hkeq
    have hl := writeX64_gpr_eq hlt v r
    have hr := writeX64_gpr_eq hlt v' r'
    change ((writeX64 rt v r).gpr[rt.toNat]'hlt).getLsbD j =
           ((writeX64 rt v' r').gpr[rt.toNat]'hlt).getLsbD j
    rw [hl, hr]
    exact hrt rfl
  · have hl := writeX64_gpr_ne h1 v r
    have hr := writeX64_gpr_ne h1 v' r'
    change ((writeX64 rt v r).gpr[k.val]'k.isLt).getLsbD j =
           ((writeX64 rt v' r').gpr[k.val]'k.isLt).getLsbD j
    rw [hl, hr]
    exact hpre k j hj (hoth h1)

/-- For `ldrh`, high bits `16 ≤ j < 64` of `rt` always agree (`false = false`) regardless of
whether the 16-bit halfword is public or private. -/
theorem ldrh_hi_bits_agree (v v' : BitVec 16) {j : Nat} (hj : 16 ≤ j) :
    (zext16 v).getLsbD j = (zext16 v').getLsbD j := by
  rw [zext16_hi_zero v hj, zext16_hi_zero v' hj]

/-- For 32-bit `ldr w`/`ldur w`, high bits `32 ≤ j < 64` of `rt` always agree (`false = false`). -/
theorem ldrw_hi_bits_agree (v v' : BitVec 32) {j : Nat} (hj : 32 ≤ j) :
    (zext32 v).getLsbD j = (zext32 v').getLsbD j := by
  rw [zext32_hi_zero v hj, zext32_hi_zero v' hj]

/-! ## Stack & Heap Alignment / Page-Boundary Specializations -/

/-- All `sp`-relative `ldr` scratch sites (`off ∈ {0, 8, 16, 24, 32}`, 8-byte aligned) stay inside
`InScratchRegion sp0` and a single 4 KiB page. -/
theorem scratch_ldr_aligned_samePage {sp0 : BitVec 64} {off : Nat}
    (hf : FrameOk sp0) (hoff8 : off % 8 = 0) (hhi : off + 8 ≤ 40) :
    (spFrame sp0 + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
    (∀ i < 8, InScratchRegion sp0 ((spFrame sp0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i)) ∧
    (∀ i < 8, samePage4k (spFrame sp0 + BitVec.ofNat 64 off)
      ((spFrame sp0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i)) := by
  have hsp := spFrame_align16 hf
  have hspn := spFrame_toNat hf
  rcases hf with ⟨_, _, hcap⟩
  have hal : (spFrame sp0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by bv_omega
  refine ⟨hal, fun i hi => scratch_slot_inRegion hhi hi, fun i hi => ?_⟩
  have hnw : (spFrame sp0 + BitVec.ofNat 64 off).toNat + i < 2 ^ 64 := by bv_omega
  exact samePage4k_of_aligned (by decide) ⟨512, by decide⟩ hal hi hnw

/-- `x29 - 16` (`ldur` 4-byte or 8-byte) is 8-byte aligned, stays inside `InFpSpillRegion sp0`,
and stays inside a single 4 KiB page. -/
theorem fpSpill_ldur_neg16_samePage {sp0 : BitVec 64} {w : Nat}
    (hf : FrameOk sp0) (hw : w ≤ 8) :
    (fpFrame sp0 + (-16#64)).toNat % 8 = 0 ∧
    (∀ i < w, InFpSpillRegion sp0 ((fpFrame sp0 + (-16#64)) + BitVec.ofNat 64 i)) ∧
    (∀ i < w, samePage4k (fpFrame sp0 + (-16#64))
      ((fpFrame sp0 + (-16#64)) + BitVec.ofNat 64 i)) := by
  rw [fpSpill_neg16_eq]
  have hsp := spFrame_align16 hf
  have hspn := spFrame_toNat hf
  rcases hf with ⟨_, _, hcap⟩
  have hal : (spFrame sp0 + 48#64).toNat % 8 = 0 := by bv_omega
  refine ⟨hal, fun i hi => ?_, fun i hi => ?_⟩
  · have := fpSpill_neg16_inRegion (sp0 := sp0) hw hi
    rw [fpSpill_neg16_eq] at this
    exact this
  · have hnw : (spFrame sp0 + 48#64).toNat + i < 2 ^ 64 := by bv_omega
    exact samePage4k_of_aligned (by decide) ⟨512, by decide⟩ hal (by omega) hnw

/-- `x29 - 4` (`ldur w`, 4-byte) is 4-byte aligned, stays inside `InFpSpillRegion sp0`,
and stays inside a single 4 KiB page. -/
theorem fpSpill_ldur_neg4_samePage {sp0 : BitVec 64} (hf : FrameOk sp0) :
    (fpFrame sp0 + (-4#64)).toNat % 4 = 0 ∧
    (∀ i < 4, InFpSpillRegion sp0 ((fpFrame sp0 + (-4#64)) + BitVec.ofNat 64 i)) ∧
    (∀ i < 4, samePage4k (fpFrame sp0 + (-4#64))
      ((fpFrame sp0 + (-4#64)) + BitVec.ofNat 64 i)) := by
  rw [fpSpill_neg4_eq]
  have hsp := spFrame_align16 hf
  have hspn := spFrame_toNat hf
  rcases hf with ⟨_, _, hcap⟩
  have hal : (spFrame sp0 + 60#64).toNat % 4 = 0 := by bv_omega
  refine ⟨hal, fun i hi => ?_, fun i hi => ?_⟩
  · have := fpSpill_neg4_inRegion (sp0 := sp0) (w := 4) (by decide) hi
    rw [fpSpill_neg4_eq] at this
    exact this
  · have hnw : (spFrame sp0 + 60#64).toNat + i < 2 ^ 64 := by bv_omega
    exact samePage4k_of_aligned (by decide) ⟨1024, by decide⟩ hal hi hnw

/-! ## Positive Occupancy & Negative Controls -/

/-- Positive occupancy: 2-byte `ldrh` header readback at `0x10004`. -/
theorem reads16_witness :
    ByteView.Reads (wrBytes (fun _ => none) 0x10004#64 2 (le16 0x0401#16)) 0x10004#64 0x0401#16 :=
  reads16_wrBytes_hit _ _ _

/-- Negative control 1: zero-extended `ldrh` can never set bit 16. -/
theorem ldrh_high_bit_refuted : ¬ ∃ v : BitVec 16, (zext16 v).getLsbD 16 = true := by
  rintro ⟨v, hv⟩
  rw [zext16_hi_zero v (by decide)] at hv
  cases hv

/-- Negative control 2: zero-extended 32-bit `ldr w`/`ldur w` can never set bit 32. -/
theorem ldrw_high_bit_refuted : ¬ ∃ v : BitVec 32, (zext32 v).getLsbD 32 = true := by
  rintro ⟨v, hv⟩
  rw [zext32_hi_zero v (by decide)] at hv
  cases hv

/-- Negative control 3: an 8-byte access at `x29 - 4` reaches byte `4` = `spFrame + 64`,
which escapes `InFpSpillRegion` into `InCalleeSaveRegion` (proving why only 4-byte `w` accesses
are valid at `[x29, #-4]`). -/
theorem ldur_neg4_8byte_escapes_fpSpill (sp0 : BitVec 64) :
    InCalleeSaveRegion sp0 ((fpFrame sp0 + (-4#64)) + 4#64) ∧
    ¬ InFpSpillRegion sp0 ((fpFrame sp0 + (-4#64)) + 4#64) := by
  have hcs : InCalleeSaveRegion sp0 ((fpFrame sp0 + (-4#64)) + 4#64) := by
    rw [fpSpill_neg4_eq]
    refine ⟨0, by decide, ?_⟩
    bv_omega
  exact ⟨hcs, fun hfp => fpSpill_disjoint_calleeSave hfp hcs⟩

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem
