/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Sp
public import IsaWitness.ModelIface.Arch.Export.KitL1BitsM
/-!
# IsaWitness.Release.Export.KitL1Bits

Card kit lane L1 (Doug D1999), piece P5: explicit bit-level values for the L1 forms.

The model unfolds (`awc32`, `awc64_snd`, `nbit64`, `zbit64`, `addInt_one`, `zeroExtend32_lt`) are
in `ModelIface.Arch.Export.KitL1BitsM` (C9).

* `AddWithCarry`: `awc_add64`/`awc_sub64`/`awc_add32`/`awc_sub32` (`a + b`, `a - b` for the
  ADD/SUB operand and carry encodings);
* flags: `sub64_flags` (SUB/CMP at 64 bits: N = `(a - b).msb`, Z = `a - b = 0`, C = `b ≤ a`
  unsigned, V = signed overflow);
* ADD/SUB (immediate): `addSubImmU_val64` (`Xn|SP ± imm`), `addSubImmU_val32` (the low word,
  zero-extended);
* conditional select: `alter_csel`/`alter_csinc`/`alter_csinv`/`alter_csneg` (`Xm`, `Xm + 1`,
  `~Xm`, `-Xm`), `selectU_val` (the selected value by arm and width), `cset_val` (CSET: 0/1).
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
open IsaWitness.ModelIface.KitL1BitsM
set_option autoImplicit false

/-- ADD with carry-in 0 at 64 bits. -/
theorem awc_add64 (a b : BitVec 64) :
    (AddWithCarry a (Forms.AddSubImm.opnd2 false b) (Forms.AddSubImm.cin false)).1 = a + b := by
  rw [IsaWitness.ModelIface.SvebCardVal.awc64]
  simp [Forms.AddSubImm.opnd2, Forms.AddSubImm.cin]

/-- SUB (`a + ~b + 1`) at 64 bits. -/
theorem awc_sub64 (a b : BitVec 64) :
    (AddWithCarry a (Forms.AddSubImm.opnd2 true b) (Forms.AddSubImm.cin true)).1 = a - b := by
  rw [IsaWitness.ModelIface.SvebCardVal.awc64]
  simp only [Forms.AddSubImm.opnd2, Forms.AddSubImm.cin, ↓reduceIte]
  bv_omega

theorem awc_add32 (a b : BitVec 32) :
    (AddWithCarry a (Forms.AddSubImm.opnd2 false b) (Forms.AddSubImm.cin false)).1 = a + b := by
  rw [awc32]
  simp [Forms.AddSubImm.opnd2, Forms.AddSubImm.cin]

theorem awc_sub32 (a b : BitVec 32) :
    (AddWithCarry a (Forms.AddSubImm.opnd2 true b) (Forms.AddSubImm.cin true)).1 = a - b := by
  rw [awc32]
  simp only [Forms.AddSubImm.opnd2, Forms.AddSubImm.cin, ↓reduceIte]
  bv_omega

private theorem if_pos_eq {p : Prop} [Decidable p] {α : Type} {x y : α} (h : p) :
    (if p then x else y) = x := by
  simp only [h, ↓reduceIte]

/-- **SUB/CMP flags, 64-bit** (`a - b`): N = sign of `a - b`, Z = `a = b`, C = `b ≤ a` unsigned,
V = signed overflow (`a - b` as integers differs from the wrapped result). -/
theorem sub64_flags (a b : BitVec 64) :
    (AddWithCarry a (Forms.AddSubImm.opnd2 true b) (Forms.AddSubImm.cin true)).2 =
      BitVec.ofBool (a - b).msb +++ BitVec.ofBool (a - b == 0) +++
        BitVec.ofBool (decide (b.toNat ≤ a.toNat)) +++
        BitVec.ofBool (decide ((a - b).toInt ≠ a.toInt - b.toInt)) := by
  show (AddWithCarry a (~~~b) 1#1).2 = _
  rw [awc64_snd]
  have hr : a + ~~~b + BitVec.setWidth 64 (1#1) = a - b := by bv_omega
  rw [hr, nbit64, zbit64]
  have hn : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := by
    rw [BitVec.toNat_not]
  have hi : (~~~b).toInt = -b.toInt - 1 := by
    rw [BitVec.toInt_not, BitVec.toInt_eq_toNat_bmod]
    have := b.isLt
    simp only [Int.bmod]
    split <;> split <;> omega
  have hc : (((a - b).toNat : Int) = (a.toNat : Int) + (~~~b).toNat + (1#1).toNat) ↔
      ¬ (b.toNat ≤ a.toNat) := by
    rw [hn, BitVec.toNat_sub]
    have := a.isLt; have := b.isLt
    simp only [BitVec.toNat_ofNat]
    constructor <;> intro h <;> omega
  have hv : ((a - b).toInt = a.toInt + (~~~b).toInt + ((1#1).toNat : Int)) ↔
      ¬ ((a - b).toInt ≠ a.toInt - b.toInt) := by
    rw [hi]; simp only [BitVec.toNat_ofNat]; constructor <;> intro h <;> omega
  congr 1
  · congr 1
    by_cases h : b.toNat ≤ a.toNat
    · have e : ¬ (((a - b).toNat : Int) = (a.toNat : Int) + (~~~b).toNat + (1#1).toNat) :=
        fun e => hc.mp e h
      simp only [e, ↓reduceIte, decide_eq_true h]; rfl
    · simp only [hc.mpr h, ↓reduceIte, decide_eq_false h]; rfl
  · by_cases h : (a - b).toInt ≠ a.toInt - b.toInt
    · have e : ¬ ((a - b).toInt = a.toInt + (~~~b).toInt + ((1#1).toNat : Int)) :=
        fun e => hv.mp e h
      simp only [e, ↓reduceIte, decide_eq_true h]; rfl
    · have e := hv.mpr h
      rw [if_pos_eq e, decide_eq_false h]; rfl

/-- **ADD/SUB (immediate), 64-bit**: `Xn|SP ± imm`. -/
theorem addSubImmU_val64 (op : Bool) (x : Forms.AddSubImm.Fields) (u : UserRegs)
    (hsf : x.sf = 1#1) :
    (addSubImmU op x u).1 =
      if op then op64U x.Rn u - Forms.AddSubImm.immOf x.imm12 x.sh
      else op64U x.Rn u + Forms.AddSubImm.immOf x.imm12 x.sh := by
  unfold addSubImmU
  simp only [hsf, ↓reduceIte]
  cases op
  · exact awc_add64 _ _
  · exact awc_sub64 _ _

/-- **ADD/SUB (immediate), 32-bit**: the low word of `Wn|WSP ± imm`, zero-extended. -/
theorem addSubImmU_val32 (op : Bool) (x : Forms.AddSubImm.Fields) (u : UserRegs)
    (hsf : x.sf ≠ 1#1) :
    (addSubImmU op x u).1 =
      Sail.BitVec.zeroExtend
        (if op then BitVec.setWidth 32 (op64U x.Rn u) - Forms.AddSubImm.immOf32 x.imm12 x.sh
        else BitVec.setWidth 32 (op64U x.Rn u) + Forms.AddSubImm.immOf32 x.imm12 x.sh) 64 := by
  unfold addSubImmU
  simp only [hsf, ↓reduceIte]
  cases op
  · exact congrArg (Sail.BitVec.zeroExtend · 64) (awc_add32 _ _)
  · exact congrArg (Sail.BitVec.zeroExtend · 64) (awc_sub32 _ _)

/-! ## Conditional select, per arm -/

theorem alter_csel {n : Nat} (v : BitVec n) : Forms.Conditional.alter false false v = v := rfl

theorem alter_csinv {n : Nat} (v : BitVec n) : Forms.Conditional.alter false true v = ~~~v := rfl

theorem alter_csinc {n : Nat} (v : BitVec n) : Forms.Conditional.alter true false v = v + 1 := by
  simp [Forms.Conditional.alter, Forms.AddSubImm.opnd2, addInt_one]

theorem alter_csneg {n : Nat} (v : BitVec n) : Forms.Conditional.alter true true v = -v := by
  simp only [Forms.Conditional.alter, Forms.AddSubImm.opnd2, ↓reduceIte]
  rw [BitVec.neg_eq_not_add, addInt_one]
  rfl

/-- **The selected value**, explicitly: `Xn` (`Wn`) if the condition holds on the user view's
flags, else the altered `Xm` (`Wm`), with register 31 reading 0 and 32-bit results
zero-extended. -/
theorem selectU_val (inc inv : Bool) (o : Forms.Conditional.Operands) (u : UserRegs) :
    selectU inc inv o u =
      if o.wide = true then
        (if holdsU o.condition u = true then rd64G o.Rn (gprVec u)
        else Forms.Conditional.alter inc inv (rd64G o.rhs (gprVec u)))
      else Sail.BitVec.zeroExtend
        (if holdsU o.condition u = true then rd32G o.Rn (gprVec u)
        else Forms.Conditional.alter inc inv (rd32G o.rhs (gprVec u))) 64 := rfl

/-- **CSET** (`CSINC Xd, XZR, XZR, cond'`): 0 if `cond'` holds, else 1. -/
theorem cset_val (o : Forms.Conditional.Operands) (u : UserRegs) (hw : o.wide = true)
    (hn : o.Rn.toNat = 31) (hm : o.rhs.toNat = 31) :
    selectU true false o u = if holdsU o.condition u = true then 0#64 else 1#64 := by
  rw [selectU_val, if_pos_eq hw]
  simp only [rd64G, hn, hm, ↓reduceIte, alter_csinc]
  rfl

end CertiFFI.Card.Rules.Release.Export.KitL1
