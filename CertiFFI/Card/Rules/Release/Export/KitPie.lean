/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Adrp
/-!
# IsaWitness.Release.Export.KitPie

Base-parametric callee summaries (Doug D2440, boss D2437): a position-independent executable is PIE (`ET_DYN`), so its
code and data sit at `b + a` for a link address `a` and a load base `b`; a summary is stated for
every load base `b` that is 4 KiB-aligned (`Aligned b`) and keeps the image in the EL0 low half
(`LowImage b hi`: `b + hi ≤ 2 ^ 55` for the image's highest link address `hi`). The link-address
form is the `b := 0` instance (`atB_zero`). This kit holds the arithmetic every callee needs:
* `atB b a := b + a`; `atB_zero`;
* `atB_toNat`: `(b + a).toNat = b.toNat + a.toNat` in the low half; `atB_low` (below `2 ^ 55`),
  `atB_bit55` (bit 55 clear: a low EL0 VA);
* `atB_ofNat_toNat`: `(b + a + i).toNat = b.toNat + a.toNat + i` for code offsets `i`;
* `atB_sub` / `atB_rel`: PC differences and PC-relative targets do not depend on `b`;
* `RegionB b R`: the PCs `b + y` for link PCs `y ∈ R`; `regionB_zero`, `regionB_atB`;
* `pageOf_atB`: the page of `b + a` is `b + pageOf a` (`ADRP` over the base; `KitL1.pageOf_add`).
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.KitL1
namespace CertiFFI.Card.Rules.Release.Export.KitPie
open IsaWitness.Release.Export
set_option autoImplicit false

/-- The load base is 4 KiB-aligned (`ADRP` pages shift with it). -/
def Aligned (b : BitVec 64) : Prop := b.toNat % 4096 = 0

/-- The image up to link address `hi` stays in the EL0 low half at base `b`. -/
def LowImage (b : BitVec 64) (hi : Nat) : Prop := b.toNat + hi ≤ 2 ^ 55

/-- The run address of link address `a` at load base `b`. -/
abbrev atB (b a : BitVec 64) : BitVec 64 := b + a

theorem atB_zero (a : BitVec 64) : atB 0 a = a := by simp [atB]

theorem atB_toNat {b a : BitVec 64} {hi : Nat} (hl : LowImage b hi) (ha : a.toNat ≤ hi) :
    (atB b a).toNat = b.toNat + a.toNat := by
  unfold LowImage at hl
  simp only [atB, BitVec.toNat_add]
  omega

theorem atB_low {b a : BitVec 64} {hi : Nat} (hl : LowImage b hi) (ha : a.toNat < hi) :
    (atB b a).toNat < 2 ^ 55 := by
  rw [atB_toNat hl (Nat.le_of_lt ha)]
  unfold LowImage at hl
  omega

/-- A run address of the image is a low EL0 VA: bit 55 is clear. -/
theorem atB_bit55 {b a : BitVec 64} {hi : Nat} (hl : LowImage b hi) (ha : a.toNat < hi) :
    (atB b a).getLsbD 55 = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (atB_low hl ha)

/-- Code offsets: `(b + e + i).toNat = b.toNat + e.toNat + i` while `e + i` is in the image. -/
theorem atB_ofNat_toNat {b e : BitVec 64} {hi i : Nat} (hl : LowImage b hi)
    (hi' : e.toNat + i ≤ hi) :
    (atB b e + BitVec.ofNat 64 i).toNat = b.toNat + e.toNat + i := by
  unfold LowImage at hl
  have hb := b.isLt
  simp only [atB, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- PC differences do not depend on the base. -/
theorem atB_sub (b x y : BitVec 64) : atB b x - atB b y = x - y := by
  simp only [atB]; bv_omega

/-- A PC-relative target (`b`, `bl`, `b.cond`, `cbz`, `adr`): `b + x + d = b + y` iff
`x + d = y`, for every base. -/
theorem atB_rel (b x d y : BitVec 64) : atB b x + d = atB b y ↔ x + d = y := by
  simp only [atB]; constructor <;> intro h <;> bv_omega

/-- The PCs at base `b` of a link-address region `R`. -/
def RegionB (b : BitVec 64) (R : BitVec 64 → Prop) (pc : BitVec 64) : Prop :=
  ∃ y, R y ∧ pc = atB b y

theorem regionB_zero (R : BitVec 64 → Prop) (pc : BitVec 64) : RegionB 0 R pc ↔ R pc := by
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [atB] using hy
  · intro h; exact ⟨pc, h, by simp [atB]⟩

theorem regionB_atB (b : BitVec 64) (R : BitVec 64 → Prop) (y : BitVec 64) (h : R y) :
    RegionB b R (atB b y) := ⟨y, h, rfl⟩

/-- `ADRP` over the base: the page of `b + a` is `b + pageOf a` for an aligned `b`. -/
theorem pageOf_atB {b : BitVec 64} (hb : Aligned b) (a : BitVec 64) :
    KitL1.pageOf (atB b a) = atB b (KitL1.pageOf a) :=
  KitL1.pageOf_add b a hb

end CertiFFI.Card.Rules.Release.Export.KitPie
