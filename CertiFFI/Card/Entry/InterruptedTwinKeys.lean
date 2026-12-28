/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunEntryInterruptedTwinKeys
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim

/-! Which table and which slot the walk of an address uses, for every granule and address size. A table at level `l`
is named by the part of the page number above it. -/
open IsaWitness.Release.Export.Entry.Interrupted.TwinKeys (stride_pos)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinKeys
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- The page number of an address, without the bits above the input range. -/
def pageNo (c : Cfg) (va : BitVec 64) : Nat := va.toNat % 2 ^ c.iaBits / 2 ^ granuleBits c.tgx

/-- The name of the table that a page number uses at level `l`. For `l = 4` it is the page number itself. -/
def key (c : Cfg) (l n : Nat) : Nat := n / 2 ^ (stride c.tgx * (4 - l))

/-- The slot of a page number in its table at level `l`. -/
def slotOf (c : Cfg) (l n : Nat) : Nat := key c (l + 1) n % 2 ^ stride c.tgx

variable {c : Cfg} {l n : Nat}

theorem key_top : key c 4 n = n := by simp [key]

/-- Table and slot at one level give the table at the next one. -/
theorem key_next (h : l ≤ 3) : key c (l + 1) n = key c l n * 2 ^ stride c.tgx + slotOf c l n := by
  have e : key c l n = key c (l + 1) n / 2 ^ stride c.tgx := by
    unfold key
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show stride c.tgx * (4 - (l + 1)) + stride c.tgx = stride c.tgx * (4 - l) by
      rw [← Nat.mul_succ]; congr 1; omega]
  rw [e, slotOf, Nat.mul_comm]
  exact (Nat.div_add_mod _ _).symm

theorem slot_small : slotOf c l n < 2 ^ stride c.tgx := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The start table is the only one of its level. -/
theorem key_start (h : n < 2 ^ (c.iaBits - granuleBits c.tgx)) (big : granuleBits c.tgx < c.iaBits)
    (few : c.iaBits - 1 - granuleBits c.tgx < stride c.tgx * 4) : key c c.startLevel n = 0 := by
  have p := stride_pos (c := c)
  unfold key
  apply Nat.div_eq_of_lt
  apply Nat.lt_of_lt_of_le h
  apply Nat.pow_le_pow_right (by omega)
  have d : (c.iaBits - 1 - granuleBits c.tgx) / stride c.tgx < 4 := Nat.div_lt_of_lt_mul few
  have m := Nat.lt_mul_div_succ (c.iaBits - 1 - granuleBits c.tgx) (show 0 < stride c.tgx by omega)
  have e : 4 - c.startLevel = (c.iaBits - 1 - granuleBits c.tgx) / stride c.tgx + 1 := by
    unfold Cfg.startLevel
    generalize (c.iaBits - 1 - granuleBits c.tgx) / stride c.tgx = q at d ⊢
    omega
  rw [e]; omega

theorem pageNo_lt (va : BitVec 64) (big : granuleBits c.tgx < c.iaBits) :
    pageNo c va < 2 ^ (c.iaBits - granuleBits c.tgx) := by
  unfold pageNo
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add, show granuleBits c.tgx + (c.iaBits - granuleBits c.tgx) = c.iaBits by omega]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The model's index of `va` below the start level. -/
theorem index_low {va : BitVec 64} (h : l ≤ 3) (fits : granuleBits c.tgx + stride c.tgx * (4 - l) ≤ c.iaBits) :
    field va.toNat ((3 - l) * stride c.tgx + granuleBits c.tgx + stride c.tgx - 1)
      ((3 - l) * stride c.tgx + granuleBits c.tgx) = slotOf c l (pageNo c va) := by
  have p := stride_pos (c := c)
  apply Nat.eq_of_testBit_eq
  intro i
  have e : stride c.tgx * (4 - l) = stride c.tgx * (3 - l) + stride c.tgx := by
    rw [show 4 - l = (3 - l) + 1 by omega, Nat.mul_succ]
  have e2 : (3 - l) * stride c.tgx = stride c.tgx * (3 - l) := Nat.mul_comm _ _
  simp only [field, slotOf, key, pageNo, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_div_two_pow,
    show 4 - (l + 1) = 3 - l by omega]
  by_cases x : i < stride c.tgx
  · have a : i < (3 - l) * stride c.tgx + granuleBits c.tgx + stride c.tgx - 1 + 1 - ((3 - l) * stride c.tgx + granuleBits c.tgx) := by omega
    have b : i + stride c.tgx * (3 - l) + granuleBits c.tgx < c.iaBits := by omega
    simp only [x, a, b, decide_true, Bool.true_and]
    congr 1; omega
  · have a : ¬ i < (3 - l) * stride c.tgx + granuleBits c.tgx + stride c.tgx - 1 + 1 - ((3 - l) * stride c.tgx + granuleBits c.tgx) := by omega
    simp [x, a]

/-- The model's index of `va` at the start level. -/
theorem index_start {va : BitVec 64} (h : l ≤ 3) (some : granuleBits c.tgx + stride c.tgx * (3 - l) < c.iaBits)
    (all : c.iaBits ≤ granuleBits c.tgx + stride c.tgx * (4 - l)) :
    field va.toNat (c.iaBits - 1) ((3 - l) * stride c.tgx + granuleBits c.tgx) = slotOf c l (pageNo c va) := by
  have e : stride c.tgx * (4 - l) = stride c.tgx * (3 - l) + stride c.tgx := by
    rw [show 4 - l = (3 - l) + 1 by omega, Nat.mul_succ]
  have e2 : (3 - l) * stride c.tgx = stride c.tgx * (3 - l) := Nat.mul_comm _ _
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [field, slotOf, key, pageNo, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_div_two_pow,
    show 4 - (l + 1) = 3 - l by omega]
  by_cases x : i + stride c.tgx * (3 - l) + granuleBits c.tgx < c.iaBits
  · have a : i < c.iaBits - 1 + 1 - ((3 - l) * stride c.tgx + granuleBits c.tgx) := by omega
    have b : i < stride c.tgx := by omega
    simp only [x, a, b, decide_true, Bool.true_and]
    congr 1; omega
  · have a : ¬ i < c.iaBits - 1 + 1 - ((3 - l) * stride c.tgx + granuleBits c.tgx) := by omega
    simp [x, a]

end CertiFFI.Card.Entry.Interrupted.TwinKeys
end
