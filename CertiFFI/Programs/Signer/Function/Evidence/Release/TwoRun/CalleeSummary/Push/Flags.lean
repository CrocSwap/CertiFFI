/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Alu
public import CertiFFI.Card.Rules.Release.Export.KitL1Cond
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.KitL1BitsM
/-!
# `Release.TwoRun.CalleeSummary.Push.Flags`: the push fast path's branch conditions (D2309 C1)

`ls_of_flags` / `eq_of_flags`: `B.LS` (`cond = 9`) holds when `C = 0` or `Z = 1`; `B.EQ`
(`cond = 0`) holds when `Z = 1`. `holds` reads only the four flags (`KitL1.holds_nzcv`), so each is
a closed check over the remaining 1-bit flags.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option autoImplicit false

theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have := b.isLt
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

/-- **`B.LS` holds** when `C = 0` or `Z = 1`. -/
theorem ls_of_flags (p : ProcState) (h : p.C = 0#1 ∨ p.Z = 1#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 p = true := by
  rw [KitL1.holds_nzcv]
  rcases bit1_cases p.N with hn | hn <;> rcases bit1_cases p.Z with hz | hz <;>
    rcases bit1_cases p.C with hc | hc <;> rcases bit1_cases p.V with hv | hv <;>
    rw [hn, hz, hc, hv] <;> first | decide | (rw [hz, hc] at h; simp at h)

/-- **`B.EQ` holds** when `Z = 1`. -/
theorem eq_of_flags (p : ProcState) (h : p.Z = 1#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 p = true := by
  rw [KitL1.holds_nzcv, h]
  rcases bit1_cases p.N with hn | hn <;> rcases bit1_cases p.C with hc | hc <;>
    rcases bit1_cases p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

/-- Bit `i` of a 4-bit flag concatenation. -/
theorem flag_c (n z c v : BitVec 1) : Sail.BitVec.extractLsb (n +++ z +++ c +++ v) 1 1 = c := by
  rcases bit1_cases n with rfl | rfl <;> rcases bit1_cases z with rfl | rfl <;>
    rcases bit1_cases c with rfl | rfl <;> rcases bit1_cases v with rfl | rfl <;> decide

theorem flag_z (n z c v : BitVec 1) : Sail.BitVec.extractLsb (n +++ z +++ c +++ v) 2 2 = z := by
  rcases bit1_cases n with rfl | rfl <;> rcases bit1_cases z with rfl | rfl <;>
    rcases bit1_cases c with rfl | rfl <;> rcases bit1_cases v with rfl | rfl <;> decide

/-- **`SUBS x, y` with `x ≤ y` (unsigned)**: no carry out, or zero. -/
theorem subs_ls (x y : BitVec 64) (h : x.toNat ≤ y.toNat) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 1 1 = 0#1 ∨
      Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 2 2 = 1#1 := by
  rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flag_c, flag_z]
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · left
    have hy := y.isLt
    have e : ((x + ~~~y + (1#1).setWidth 64).toNat : Int) = (x.toNat : Int) + (~~~y).toNat +
        (1#1).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [if_pos e]
  · right
    have hxy : x = y := BitVec.eq_of_toNat_eq heq
    subst hxy
    have : x + ~~~x + (1#1).setWidth 64 = 0#64 := by bv_omega
    rw [this]
    rfl

/-- **`SUBS x, y` with `x = y`**: zero. -/
theorem subs_eq (x : BitVec 64) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~x) 1#1).2 2 2 = 1#1 := by
  rcases subs_ls x x (Nat.le_refl _) with h | h
  · rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flag_z]
    have : x + ~~~x + (1#1).setWidth 64 = 0#64 := by bv_omega
    rw [this]
    rfl
  · exact h

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
