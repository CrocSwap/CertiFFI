/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Card.Interrupt.SpanAt
public import CertiFFI.Card.Walk.Uxtx

/-! A fixed read-only table. The caller supplies the list and a read grant
for each element. Index bounds select an actual element, including when
several tables share storage. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Table
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

def addr (base : BitVec 64) (size i : Nat) := base + BitVec.ofNat 64 (size * i)

def scope (base : BitVec 64) (size extent : Nat) (p : BitVec 64) : Prop :=
  ∃ j < size * extent, p = base + BitVec.ofNat 64 j

variable {w n : Nat}

theorem mask_lt (x m : BitVec w) (hm : m.toNat < n) : (x &&& m).toNat < n := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right hm

theorem width_lt (x : BitVec w) (h : 2^w ≤ n) : x.toNat < n :=
  Nat.lt_of_lt_of_le x.isLt h

theorem narrow_lt (x : BitVec w) (hw : w ≤ 64) (h : 2^w ≤ n) :
    (x.setWidth 64).toNat < n := by
  rw [BitVec.toNat_setWidth_of_le hw]
  exact width_lt x h

theorem uxtw_lt (x : BitVec 64) (h : x.toNat < n) : (x.setWidth 32).toNat < n := by
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- A narrow scalar argument and an explicit low-bit mask give the same list index. -/
theorem low_index (x : BitVec w) (k : Nat) (hk : k ≤ w) :
    (x.extractLsb' 0 k).toNat = (x &&& BitVec.ofNat w (2^k - 1)).toNat := by
  have le : 2^k ≤ (2:Nat)^w := Nat.pow_le_pow_right (by decide) hk
  have pos : 0 < (2:Nat)^k := Nat.two_pow_pos k
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2^k - 1 < 2^w), Nat.and_two_pow_sub_one_eq_mod]

theorem shift_addr (base x : BitVec 64) (sh : Nat) :
    base + (x <<< sh) = addr base (2^sh) x.toNat := by
  unfold addr
  apply congrArg (base + ·)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, BitVec.toNat_ofNat]

private theorem append_addr (base : BitVec 64) (x : BitVec 32) (sh : Nat) :
    base + (BitVec.append x (0#sh)).setWidth 64 = addr base (2^sh) x.toNat := by
  unfold addr
  apply congrArg (base + ·)
  apply BitVec.eq_of_toNat_eq
  have app : (BitVec.append x (0#sh)).toNat = (x.toNat <<< sh) ||| (0#sh).toNat :=
    BitVec.toNat_append x (0#sh)
  simp only [BitVec.toNat_setWidth, app, Nat.zero_mod, Nat.or_zero,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]

theorem uxtw_addr (base x : BitVec 64) (sh : Nat) (hs : sh ≤ 3) :
    base + AddSubExtend.regValue (AddSubExtend.kind 2#3) sh x =
      addr base (2^sh) (x.setWidth 32).toNat := by
  rcases (by omega : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 3) with rfl | rfl | rfl | rfl
  · exact append_addr base (x.setWidth 32) 0
  · exact append_addr base (x.setWidth 32) 1
  · exact append_addr base (x.setWidth 32) 2
  · exact append_addr base (x.setWidth 32) 3

private theorem append_sign (x : BitVec 32) (sh : Nat) (h : x.toNat < 2^31) :
    (BitVec.append x (0#sh)).signExtend 64 = (BitVec.append x (0#sh)).setWidth 64 := by
  apply BitVec.signExtend_eq_setWidth_of_msb_false
  have top : x.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  exact (BitVec.msb_append (x := x) (y := 0#sh)).trans (by simp [top])

/-- An index of type `int` (SXTW). Below 2^31 its sign bit is clear, so it is the same place as without a sign. -/
theorem sxtw_addr (base x : BitVec 64) (sh : Nat) (hs : sh ≤ 3) (hx : x.toNat < 2^31) :
    base + AddSubExtend.regValue (AddSubExtend.kind 6#3) sh x = addr base (2^sh) x.toNat := by
  have low : (x.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))
  have wide : AddSubExtend.regValue (AddSubExtend.kind 6#3) sh x = AddSubExtend.regValue (AddSubExtend.kind 2#3) sh x := by
    rcases (by omega : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 3) with rfl | rfl | rfl | rfl <;>
      exact append_sign (x.setWidth 32) _ (low ▸ hx)
  rw [wide, uxtw_addr base x sh hs, low]

theorem uxtx_addr (base x : BitVec 64) (sh : Nat) (hs : sh ≤ 3) :
    base + AddSubExtend.regValue (AddSubExtend.kind 3#3) sh x =
      addr base (2^sh) x.toNat := by
  have off : AddSubExtend.regValue (AddSubExtend.kind 3#3) sh x = x <<< sh :=
    IsaWitness.ModelIface.Decode.Export.KitExtendM.regValue_uxtx sh (by omega) x
  rw [off, shift_addr]

structure InputAt (s : State) (base : BitVec 64) (size extent alignment : Nat)
    (xs : List (BitVec (size * 8))) : Prop where
  len : xs.length = extent
  low : base.toNat + size * extent ≤ 2^55
  aligned : base.toNat % alignment = 0
  read : ∀ i (hi : i < xs.length),
    ReadOK s (Translate.el0ReadByte? (seeReset s)) (addr base size i) size xs[i]

abbrev Input (s : State) (base : BitVec 64) (size extent : Nat) :=
  InputAt s base size extent size

/-- Element spacing is independent of the caller's base alignment. -/
theorem InputAt.byteSpan {s : State} {base : BitVec 64} {size extent alignment i : Nat}
    {xs : List (BitVec (size * 8))} {P : BitVec 64 → Prop}
    (inp : InputAt s base size extent alignment xs) (hi : i < xs.length)
    (cover : ∀ p, scope base size extent p → P p) :
    SpanAt P (addr base size i) size 1 := by
  have whole : SpanAt P base (size * extent) alignment :=
    ⟨inp.low, inp.aligned, fun j hj => cover _ ⟨j, hj, rfl⟩⟩
  have fit : size * i + size ≤ size * extent := by
    rw [← Nat.mul_succ, ← inp.len]
    exact Nat.mul_le_mul_left _ hi
  exact whole.narrow _ fit rfl (Nat.mod_one _)

theorem Input.span {s : State} {base : BitVec 64} {size extent i : Nat}
    {xs : List (BitVec (size * 8))} {P : BitVec 64 → Prop}
    (inp : Input s base size extent xs) (hi : i < xs.length)
    (cover : ∀ p, scope base size extent p → P p) :
    SpanAt P (addr base size i) size size := by
  have whole : SpanAt P base (size * extent) size :=
    ⟨inp.low, inp.aligned, fun j hj => cover _ ⟨j, hj, rfl⟩⟩
  have fit : size * i + size ≤ size * extent := by
    rw [← Nat.mul_succ, ← inp.len]
    exact Nat.mul_le_mul_left _ hi
  apply whole.narrow _ fit rfl
  have low := inp.low
  change (base + BitVec.ofNat 64 (size * i)).toNat % size = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : size * i < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + size * i < 2^64),
    Nat.add_mul_mod_self_left, inp.aligned]

end CertiFFI.Card.Entry.CallSafety.Table
end
