/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# `PublicInverseLoop.Mem.Frame` (D2608 Lane M, M1–M2)

Generic stack-frame geometry, three-region partition, callee-below disjointness,
4 KiB page-boundary alignment lemmas, and byte-view frame preservation for
`PublicInverse_loop` (no tracked image constants).

Stack layout (entry `sp0`, `FrameOk sp0`):
- `spFrame sp0 := sp0 - 160#64` (post `sub sp, sp, #0xa0`)
- `fpFrame sp0 := spFrame sp0 + 64#64` (post `add x29, sp, #0x40`)
- Three disjoint regions of `InCallerFrame sp0` (`[spFrame, spFrame + 160)`):
  1. `InScratchRegion sp0`    : `[spFrame + 0,  spFrame + 40)`  (`ldr`/`str` at `0, 8, 16, 24, 32`)
  2. `InFpSpillRegion sp0`    : `[spFrame + 40, spFrame + 64)`  (`ldur`/`stur`/`ldp` at `x29 - 24, -16, -4`)
  3. `InCalleeSaveRegion sp0` : `[spFrame + 64, spFrame + 160)` (`stp`/`ldp` at `64, 80, 96, 112, 128, 144`)
- Strictly disjoint from callee scratch `InCalleeBelow sp0` (`[spFrame - 64, spFrame)`, covering
  both `Alloc` `[spFrame - 32, spFrame)` and `DecRef` `[spFrame - 64, spFrame)`).
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem
set_option autoImplicit false

/-- Entry stack-pointer precondition for `PublicInverse_loop`:
16-byte aligned, low canonical VA (`≤ 2^55`), and at least `224 = 160 + 64` bytes above `0`
so both the 160-byte caller frame and the 64-byte callee scratch below it do not wrap. -/
def FrameOk (sp0 : BitVec 64) : Prop :=
  sp0.toNat % 16 = 0 ∧ 224 ≤ sp0.toNat ∧ sp0.toNat ≤ 2 ^ 55

/-- Post-prologue stack pointer (`sub sp, sp, #0xa0`). -/
def spFrame (sp0 : BitVec 64) : BitVec 64 := sp0 - 160#64

/-- Post-prologue frame pointer (`add x29, sp, #0x40`). -/
def fpFrame (sp0 : BitVec 64) : BitVec 64 := spFrame sp0 + 64#64

/-- Byte membership in `[base, base + len)` (in 64-bit modular VA arithmetic). -/
def InRange (base : BitVec 64) (len : Nat) (va : BitVec 64) : Prop :=
  ∃ i < len, va = base + BitVec.ofNat 64 i

/-- Full 160-byte `PublicInverse_loop` stack frame `[spFrame, spFrame + 160)`. -/
def InCallerFrame (sp0 va : BitVec 64) : Prop :=
  InRange (spFrame sp0) 160 va

/-- Scratch region `[spFrame + 0, spFrame + 40)` for `sp`-relative `ldr`/`str`. -/
def InScratchRegion (sp0 va : BitVec 64) : Prop :=
  InRange (spFrame sp0) 40 va

/-- Frame-pointer spill region `[spFrame + 40, spFrame + 64)` for `x29`-relative `ldur`/`stur`/`ldp`. -/
def InFpSpillRegion (sp0 va : BitVec 64) : Prop :=
  InRange (spFrame sp0 + 40#64) 24 va

/-- Callee-saved register region `[spFrame + 64, spFrame + 160)` for prologue `stp` / epilogue `ldp`. -/
def InCalleeSaveRegion (sp0 va : BitVec 64) : Prop :=
  InRange (spFrame sp0 + 64#64) 96 va

/-- Callee scratch region `[spFrame - 64, spFrame)` used by `DecRef` (`-64`) and `Alloc` (`-32`). -/
def InCalleeBelow (sp0 va : BitVec 64) : Prop :=
  InRange (spFrame sp0 - 64#64) 64 va

/-- `Alloc` callee scratch region `[spFrame - 32, spFrame)`. -/
def InAllocBelow (sp0 va : BitVec 64) : Prop :=
  InRange (spFrame sp0 - 32#64) 32 va

/-- Two 64-bit addresses lie in the same 4 KiB page. -/
def samePage4k (a b : BitVec 64) : Prop :=
  a.toNat / 4096 = b.toNat / 4096

/-! ## Arithmetic & Alignment of `spFrame` / `fpFrame` -/

theorem spFrame_toNat {sp0 : BitVec 64} (h : FrameOk sp0) :
    (spFrame sp0).toNat = sp0.toNat - 160 := by
  rcases h with ⟨_, hlo, _⟩
  unfold spFrame
  have h1 : sp0.toNat < 2 ^ 64 := sp0.isLt
  bv_omega

theorem fpFrame_toNat {sp0 : BitVec 64} (h : FrameOk sp0) :
    (fpFrame sp0).toNat = sp0.toNat - 96 := by
  have hs := spFrame_toNat h
  rcases h with ⟨_, hlo, _⟩
  unfold fpFrame
  have h1 : sp0.toNat < 2 ^ 64 := sp0.isLt
  bv_omega

theorem spFrame_align16 {sp0 : BitVec 64} (h : FrameOk sp0) :
    (spFrame sp0).toNat % 16 = 0 := by
  rw [spFrame_toNat h]
  rcases h with ⟨hal, hlo, _⟩
  omega

theorem fpFrame_align16 {sp0 : BitVec 64} (h : FrameOk sp0) :
    (fpFrame sp0).toNat % 16 = 0 := by
  rw [fpFrame_toNat h]
  rcases h with ⟨hal, hlo, _⟩
  omega

theorem spFrame_add_160 (sp0 : BitVec 64) :
    spFrame sp0 + 160#64 = sp0 := by
  unfold spFrame
  bv_omega

theorem inCallerFrame_lowVA {sp0 va : BitVec 64} (h : FrameOk sp0)
    (hva : InCallerFrame sp0 va) : va.toNat < 2 ^ 55 := by
  rcases hva with ⟨i, hi, rfl⟩
  have hs := spFrame_toNat h
  rcases h with ⟨_, hlo, hhi⟩
  bv_omega

/-! ## Three-Region Partition & Pairwise Disjointness -/

theorem inScratch_inCallerFrame {sp0 va : BitVec 64} (h : InScratchRegion sp0 va) :
    InCallerFrame sp0 va := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, by omega, rfl⟩

theorem inFpSpill_inCallerFrame {sp0 va : BitVec 64} (h : InFpSpillRegion sp0 va) :
    InCallerFrame sp0 va := by
  rcases h with ⟨i, hi, rfl⟩
  refine ⟨40 + i, by omega, ?_⟩
  bv_omega

theorem inCalleeSave_inCallerFrame {sp0 va : BitVec 64} (h : InCalleeSaveRegion sp0 va) :
    InCallerFrame sp0 va := by
  rcases h with ⟨i, hi, rfl⟩
  refine ⟨64 + i, by omega, ?_⟩
  bv_omega

theorem scratch_disjoint_fpSpill {sp0 va : BitVec 64}
    (h1 : InScratchRegion sp0 va) (h2 : InFpSpillRegion sp0 va) : False := by
  rcases h1 with ⟨i, hi, rfl⟩
  rcases h2 with ⟨j, hj, heq⟩
  bv_omega

theorem scratch_disjoint_calleeSave {sp0 va : BitVec 64}
    (h1 : InScratchRegion sp0 va) (h2 : InCalleeSaveRegion sp0 va) : False := by
  rcases h1 with ⟨i, hi, rfl⟩
  rcases h2 with ⟨j, hj, heq⟩
  bv_omega

theorem fpSpill_disjoint_calleeSave {sp0 va : BitVec 64}
    (h1 : InFpSpillRegion sp0 va) (h2 : InCalleeSaveRegion sp0 va) : False := by
  rcases h1 with ⟨i, hi, rfl⟩
  rcases h2 with ⟨j, hj, heq⟩
  bv_omega

/-! ## Disjointness from Callee Scratch (`Alloc` / `DecRef`) -/

theorem inAllocBelow_inCalleeBelow {sp0 va : BitVec 64} (h : InAllocBelow sp0 va) :
    InCalleeBelow sp0 va := by
  rcases h with ⟨i, hi, rfl⟩
  refine ⟨32 + i, by omega, ?_⟩
  bv_omega

theorem callerFrame_disjoint_calleeBelow {sp0 va : BitVec 64}
    (h1 : InCallerFrame sp0 va) (h2 : InCalleeBelow sp0 va) : False := by
  rcases h1 with ⟨i, hi, rfl⟩
  rcases h2 with ⟨j, hj, heq⟩
  bv_omega

theorem callerFrame_disjoint_allocBelow {sp0 va : BitVec 64}
    (h1 : InCallerFrame sp0 va) (h2 : InAllocBelow sp0 va) : False :=
  callerFrame_disjoint_calleeBelow h1 (inAllocBelow_inCalleeBelow h2)

/-! ## Exact Address Formation for Every Stack Slot in `PublicInverse_loop` -/

theorem fpSpill_neg24_eq (sp0 : BitVec 64) :
    fpFrame sp0 + (-24#64) = spFrame sp0 + 40#64 := by
  unfold fpFrame
  bv_omega

theorem fpSpill_neg16_eq (sp0 : BitVec 64) :
    fpFrame sp0 + (-16#64) = spFrame sp0 + 48#64 := by
  unfold fpFrame
  bv_omega

theorem fpSpill_neg4_eq (sp0 : BitVec 64) :
    fpFrame sp0 + (-4#64) = spFrame sp0 + 60#64 := by
  unfold fpFrame
  bv_omega

/-- Any `sp`-relative scratch access at offset `off` and width `w` with `off + w ≤ 40`
stays inside `InScratchRegion` (covers all `ldr`/`str` at offsets `0, 8, 16, 24, 32`). -/
theorem scratch_slot_inRegion {sp0 : BitVec 64} {off w i : Nat}
    (hbound : off + w ≤ 40) (hi : i < w) :
    InScratchRegion sp0 ((spFrame sp0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) := by
  refine ⟨off + i, by omega, ?_⟩
  bv_omega

/-- `x29 - 24` with width `w ≤ 16` (covers 8-byte `ldur`/`stur` and 16-byte `ldp [x29, #-24]`). -/
theorem fpSpill_neg24_inRegion {sp0 : BitVec 64} {w i : Nat}
    (hw : w ≤ 16) (hi : i < w) :
    InFpSpillRegion sp0 ((fpFrame sp0 + (-24#64)) + BitVec.ofNat 64 i) := by
  rw [fpSpill_neg24_eq]
  exact ⟨i, by omega, rfl⟩

/-- `x29 - 16` with width `w ≤ 8` (covers 4-byte and 8-byte `ldur`/`stur`). -/
theorem fpSpill_neg16_inRegion {sp0 : BitVec 64} {w i : Nat}
    (hw : w ≤ 8) (hi : i < w) :
    InFpSpillRegion sp0 ((fpFrame sp0 + (-16#64)) + BitVec.ofNat 64 i) := by
  rw [fpSpill_neg16_eq]
  refine ⟨8 + i, by omega, ?_⟩
  bv_omega

/-- `x29 - 4` with width `w ≤ 4` (covers 4-byte `ldur`/`stur`). -/
theorem fpSpill_neg4_inRegion {sp0 : BitVec 64} {w i : Nat}
    (hw : w ≤ 4) (hi : i < w) :
    InFpSpillRegion sp0 ((fpFrame sp0 + (-4#64)) + BitVec.ofNat 64 i) := by
  rw [fpSpill_neg4_eq]
  refine ⟨20 + i, by omega, ?_⟩
  bv_omega

/-- Any `sp`-relative callee-save `stp`/`ldp` at `off ∈ [64, 144]` with `off + w ≤ 160`
stays inside `InCalleeSaveRegion`. -/
theorem calleeSave_slot_inRegion {sp0 : BitVec 64} {off w i : Nat}
    (hlo : 64 ≤ off) (hhi : off + w ≤ 160) (hi : i < w) :
    InCalleeSaveRegion sp0 ((spFrame sp0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) := by
  refine ⟨(off - 64) + i, by omega, ?_⟩
  bv_omega

/-! ## 4 KiB Page-Boundary Alignment Lemmas -/

/-- Any `align`-byte aligned non-wrapping access of width `≤ align` where `align ∣ 4096`
lies entirely within a single 4 KiB page. -/
theorem samePage4k_of_aligned {base : BitVec 64} {align i : Nat}
    (hpos : 0 < align) (hdvd : align ∣ 4096) (hal : base.toNat % align = 0)
    (hi : i < align) (hnoWrap : base.toNat + i < 2 ^ 64) :
    samePage4k base (base + BitVec.ofNat 64 i) := by
  unfold samePage4k
  have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hnoWrap]
  rw [hadd]
  rcases hdvd with ⟨k, hk⟩
  have hq : base.toNat = align * (base.toNat / align) := by
    have := Nat.div_add_mod base.toNat align
    omega
  have hkpos : 0 < k := by
    cases k with
    | zero => simp at hk
    | succ k' => exact Nat.succ_pos k'
  have hdiv : (base.toNat + i) / 4096 = base.toNat / 4096 := by
    rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [hq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.add_zero]
    rw [Nat.mul_div_right _ hpos]
  exact hdiv.symm

/-- Specialized `ldrh [base, #4]` page-boundary lemma: for any 8-byte aligned object base,
the 2-byte header read `[base + 4, base + 6)` automatically does not wrap and stays in one 4 KiB page. -/
theorem ldrh_header4_samePage4k {base : BitVec 64} {i : Nat}
    (hal : base.toNat % 8 = 0) (hi : i < 2) :
    samePage4k (base + 4#64) ((base + 4#64) + BitVec.ofNat 64 i) := by
  have hal2 : (base + 4#64).toNat % 2 = 0 := by bv_omega
  have hnw2 : (base + 4#64).toNat + i < 2 ^ 64 := by bv_omega
  exact samePage4k_of_aligned (by decide) ⟨2048, by decide⟩ hal2 hi hnw2

/-- Specialized 16-byte aligned `ldp`/`stp` page-boundary lemma. -/
theorem pair16_samePage4k {base : BitVec 64} {i : Nat}
    (hal : base.toNat % 16 = 0) (hi : i < 16) (hnoWrap : base.toNat + 16 < 2 ^ 64) :
    samePage4k base (base + BitVec.ofNat 64 i) :=
  samePage4k_of_aligned (by decide) ⟨256, by decide⟩ hal hi (by omega)

/-! ## Generic Byte-View Frame Preservation (for A/K `HeapAt` & Callee-Save Framing) -/

/-- Write `n` bytes starting at `p` into a partial byte view `V`. -/
def wrBytes (V : BitVec 64 → Option (BitVec 8)) (p : BitVec 64) (n : Nat)
    (f : Nat → BitVec 8) (a : BitVec 64) : Option (BitVec 8) :=
  if (a - p).toNat < n then some (f (a - p).toNat) else V a

theorem wrBytes_hit (V : BitVec 64 → Option (BitVec 8)) (p : BitVec 64)
    {n i : Nat} (f : Nat → BitVec 8) (hi : i < n) (hn : n < 2 ^ 64) :
    wrBytes V p n f (p + BitVec.ofNat 64 i) = some (f i) := by
  have he : ((p + BitVec.ofNat 64 i) - p).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  simp only [wrBytes, he, hi, ↓reduceIte]

theorem wrBytes_eq_of_disjoint (V : BitVec 64 → Option (BitVec 8)) (p : BitVec 64)
    {n : Nat} (f : Nat → BitVec 8) {a : BitVec 64}
    (hdisj : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    wrBytes V p n f a = V a := by
  unfold wrBytes
  split
  · rename_i hlt
    exfalso
    apply hdisj (a - p).toNat hlt
    bv_omega
  · rfl

/-- Any write whose byte span `[p, p + n)` is disjoint from a target byte `a` preserves `V a`.
In particular, a write to a non-root stack slot preserves any caller root slot living elsewhere
in `InCallerFrame sp0` (aligned with A/K `Heap.private_frame_preserves`). -/
theorem wrBytes_preserves_of_span_disjoint
    (V : BitVec 64 → Option (BitVec 8)) {p q : BitVec 64} {n m j : Nat} (f : Nat → BitVec 8)
    (hj : j < m)
    (hdisj : ∀ i < n, q + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 i) :
    wrBytes V p n f (q + BitVec.ofNat 64 j) = V (q + BitVec.ofNat 64 j) :=
  let _ := hj
  wrBytes_eq_of_disjoint V p f hdisj

/-- Any write whose byte span lies inside `InCallerFrame sp0` preserves `V a` for every address `a`
outside `InCallerFrame sp0` (including all heap bytes outside the caller frame and all
`InCalleeBelow sp0` bytes). -/
theorem wrBytes_preserves_outside_callerFrame
    (V : BitVec 64 → Option (BitVec 8)) {sp0 p a : BitVec 64} {n : Nat} (f : Nat → BitVec 8)
    (hspan : ∀ i < n, InCallerFrame sp0 (p + BitVec.ofNat 64 i))
    (hout : ¬ InCallerFrame sp0 a) :
    wrBytes V p n f a = V a := by
  apply wrBytes_eq_of_disjoint
  intro i hi heq
  exact hout (heq ▸ hspan i hi)

/-! ## Positive Occupancy & Negative Controls -/

/-- Concrete positive occupancy of `FrameOk`. -/
theorem frameOk_witness : FrameOk 0x10000#64 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Negative control 1: an unaligned 2-byte `ldrh` at `0x1fff` crosses a 4 KiB page boundary. -/
theorem ldrh_page_cross_refuted :
    ¬ samePage4k 0x1fff#64 (0x1fff#64 + 1#64) := by
  unfold samePage4k
  decide

/-- Negative control 2: `spFrame - 8` lies in `InCalleeBelow` and is rejected from `InCallerFrame`. -/
theorem outOfFrame_neg_refuted :
    InCalleeBelow 0x10000#64 (spFrame 0x10000#64 - 8#64) ∧
    ¬ InCallerFrame 0x10000#64 (spFrame 0x10000#64 - 8#64) := by
  have hbelow : InCalleeBelow 0x10000#64 (spFrame 0x10000#64 - 8#64) := by
    refine ⟨56, by decide, ?_⟩
    unfold spFrame
    decide
  exact ⟨hbelow, fun hin => callerFrame_disjoint_calleeBelow hin hbelow⟩

/-- Negative control 3: an 8-byte (not 16-byte) aligned `sp0` fails `FrameOk`. -/
theorem frame_unaligned_refuted : ¬ FrameOk 0x10008#64 := by
  intro ⟨hal, _, _⟩
  revert hal
  decide

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem
