/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0
public import IsaWitness.Release.Export.LtbCt0View

/-!
# `Generic.Card.LessThanBit.CT0Entry`: the card's entry facts at the CT0 witness states (O16)

At IsaWitness's two CT0 witness states `LtbCt0Witness.stK k` (code at `0x80`, limbs at VA `8`
and `0x48`, witness-only layout): the code image (`codeImage_stK`), the limb objects in the
EL0 read view with their PAs in `secK` (`limbPAs_stK`), CT0's entry scope
(`scope_stK : LtbScope 0x80 0 0x40 secK r0K 0`, rev 4) and the card's view `XView`
(`xview_stK`) at the limbs `a = (k ? 1 : 0), b = (k ? 0 : 1)`.
-/

@[expose] public section
set_option autoImplicit false

open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun IsaWitness.Std.Translate
open IsaWitness.Release.Export.LtbCt0Witness (stK secK)
namespace CertiFFI.Generic.Card.LessThanBit.CT0Entry

/-- The limb `a` at `stK k`. -/
def limbA (k : Bool) : BitVec 64 := if k then 1#64 else 0#64
/-- The limb `b` at `stK k`. -/
def limbB (k : Bool) : BitVec 64 := if k then 0#64 else 1#64

theorem va_eq (o i : Nat) :
    BitVec.ofNat 64 o + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (o + 8 + i) := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem pc_eq (j i : Nat) (_hj : j < 35) (_hi : i < 4) :
    0x80#64 + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x80 + 4 * j + i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem pc_eq0 (j : Nat) (hj : j < 35) :
    0x80#64 + BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 (0x80 + 4 * j + 0) := by
  rw [← pc_eq j 0 hj (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp

/-- The page bytes at `0x80` are the card's words. -/
theorem page_words : ∀ j, j < 35 → ∀ i, i < 4 →
    IsaWitness.Release.Export.LtbWitness.pageByte (0x80 + 4 * j + i) = cb j i := by
  decide +kernel

theorem codeByte (k : Bool) (j i : Nat) (hj : j < 35) (hi : i < 4) :
    el0ReadByte? (stK k) (BitVec.ofNat 64 (0x80 + 4 * j + i)) = some (cb j i) ∧
      (el0FetchPA? (stK k) (BitVec.ofNat 64 (0x80 + 4 * j + i))).isSome := by
  rw [← page_words j hj i hi]
  exact IsaWitness.Release.Export.LtbCt0Witness.codeByte_stK k _ (by omega) (by omega)

/-- **The card's code image at `stK k`.** -/
theorem codeImage_stK (k : Bool) : CodeImage 0x80#64 (stK k) := by
  intro j hj
  obtain ⟨r0, f0⟩ := codeByte k j 0 hj (by omega)
  obtain ⟨r1, f1⟩ := codeByte k j 1 hj (by omega)
  obtain ⟨r2, f2⟩ := codeByte k j 2 hj (by omega)
  obtain ⟨r3, f3⟩ := codeByte k j 3 hj (by omega)
  unfold IsaWitness.Release.Export.CodeFetchView.CodeAtPC
  have e1 : (0x80#64 + BitVec.ofNat 64 (4 * j)) + 1 = 0x80#64 + BitVec.ofNat 64 (4 * j) +
    BitVec.ofNat 64 1 := rfl
  have e2 : (0x80#64 + BitVec.ofNat 64 (4 * j)) + 2 = 0x80#64 + BitVec.ofNat 64 (4 * j) +
    BitVec.ofNat 64 2 := rfl
  have e3 : (0x80#64 + BitVec.ofNat 64 (4 * j)) + 3 = 0x80#64 + BitVec.ofNat 64 (4 * j) +
    BitVec.ofNat 64 3 := rfl
  rw [e1, e2, e3, pc_eq j 1 hj (by omega), pc_eq j 2 hj (by omega), pc_eq j 3 hj (by omega),
    pc_eq0 j hj]
  exact ⟨r0, r1, r2, r3, f0, f1, f2, f3⟩

/-- The limb reads at `stK k`: `a` at `0 + 8`, `b` at `0x40 + 8`. -/
theorem limbRead (k : Bool) (o : Nat) (ho : o = 0 ∨ o = 0x40) (i : Nat) (hi : i < 32) :
    el0ReadByte? (stK k) (BitVec.ofNat 64 o + 8 + BitVec.ofNat 64 i) =
      some (limbByte (if o = 0 then limbA k else limbB k) 0 0 0 i) ∧
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (stK k)
      (BitVec.ofNat 64 o + 8 + BitVec.ofNat 64 i) := by
  rw [va_eq]
  refine ⟨?_, IsaWitness.Release.Export.LtbCt0Witness.normalLeaf_stK k _ (by omega)⟩
  rw [IsaWitness.Release.Export.LtbCt0Witness.readByte_stK k _ (by omega)]
  congr 1
  revert i
  rcases ho with rfl | rfl <;> cases k <;> decide

/-- **The limb objects at `stK k`** (CT0 rev 2's `LimbPAs`). -/
theorem limbPAs_stK (k : Bool) (o : Nat) (ho : o = 0 ∨ o = 0x40) :
    LimbPAs (BitVec.ofNat 64 o) secK (stK k) := by
  intro i hi
  obtain ⟨r, n⟩ := limbRead k o ho i hi
  exact ⟨by rw [r]; rfl, n,
    IsaWitness.Release.Export.LtbCt0Witness.limbPAs k _ o rfl ho i hi⟩

/-- The walk baseline for the witness pair (rev 4): `stK`'s registers, the same for both `k`. -/
noncomputable def r0K : Regs := IsaWitness.Release.Export.LtbCt0Witness.regsK

/-- Both witness states sit at the baseline: their registers are `r0K`. -/
theorem walkBase_stK (k : Bool) : WalkBase r0K (stK k) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **CT0's entry scope at `stK k`** (rev 5: `WalkBase r0K`, no `FEAT_PMUv3_ICNTR`). -/
theorem scope_stK (k : Bool) : LtbScope 0x80#64 0#64 0x40#64 secK r0K 0 (stK k) := by
  obtain ⟨hpc, hx, -, -, off, user, nmi, quiet, tme, btt, edesr, fr, prof⟩ :=
    IsaWitness.Release.Export.LtbCt0Witness.scope_stK k
  exact ⟨hpc, codeImage_stK k, walkBase_stK k, hx, limbPAs_stK k 0 (.inl rfl),
    limbPAs_stK k 0x40 (.inr rfl),
    off, user, nmi, quiet, tme, btt, edesr, fr, prof, by cases k <;> decide +kernel⟩

theorem fetchBacked_stK (k : Bool) : FetchBacked 0x80#64 (stK k) :=
  fun _ _ c hc =>
    IsaWitness.Release.Export.LtbCt0Witness.readsBacked_stK k _ c hc _

/-- **The card's view at `stK k`**, at the limbs `a = (limbA k, 0, 0, 0)`,
`b = (limbB k, 0, 0, 0)`. -/
theorem xview_stK (k : Bool) :
    XView 0x80#64 0#64 0x40#64 (limbA k) 0 0 0 (limbB k) 0 0 0 (stK k) := by
  unfold XView
  rw [IsaWitness.Release.Export.LtbCt0Witness.seeReset_stK]
  refine ⟨codeImage_stK k,
    IsaWitness.Release.Export.LtbCt0Witness.readDescDisjoint_stK k,
    fun i hi => limbRead k 0 (.inl rfl) i hi, fun i hi => limbRead k 0x40 (.inr rfl) i hi,
    by decide, by decide, fetchBacked_stK k, by decide⟩

end CertiFFI.Generic.Card.LessThanBit.CT0Entry
