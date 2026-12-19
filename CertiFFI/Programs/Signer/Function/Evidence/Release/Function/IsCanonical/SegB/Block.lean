/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB.Trace
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM4
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView

/-! The three STPs construct a header and four little-endian limbs. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std.UserView.Abi IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (wr le)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push (le_app_lo le_app_hi)
set_option autoImplicit false

private theorem hit (V : VA → Option (BitVec 8)) (p : VA) (n : Nat) (f : Nat → BitVec 8)
    (i : Nat) (hi : i < n) (hn : n ≤ 16) :
    wr V p n f (addr p i) = some (f i) := by
  have he : (addr p i - p).toNat = i := by
    unfold addr
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [wr, he, hi, ↓reduceIte]

private theorem miss (V : VA → Option (BitVec 8)) (p : VA) (n : Nat) (f : Nat → BitVec 8)
    (a b i : Nat) (hi : i < 16) (ha : a ≤ 24) (hb : b ≤ 24) (hn : n ≤ 16)
    (h : b + i < a ∨ a + n ≤ b + i) :
    wr V (addr p a) n f (addr (addr p b) i) = V (addr (addr p b) i) := by
  apply CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent.wr_out (by omega)
  rintro ⟨j, hj, he⟩
  unfold addr at he
  rw [BitVec.add_assoc, BitVec.add_assoc] at he
  have cancel (a b : VA) (h : p + a = p + b) : a = b := by bv_omega
  have he' := congrArg BitVec.toNat (cancel _ _ he)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at he'
  omega

theorem firstPair (e : Ent) (i : Nat) (hi : i < 16) :
    e.viewAt 9 (addr (addr e.blk 8) i) = some (le (e.g0[21] ++ e.g0[20]) i) := by
  refine (miss (e.viewAt 8) e.blk 16 (le (e.g0[23] ++ e.g0[22])) 24 8 i hi
    (by decide) (by decide) (by decide) (by omega)).trans ?_
  have hz : e.blk = addr e.blk 0 := (BitVec.add_zero _).symm
  have h := miss (e.viewAt 6) e.blk 8 (le e.hdr) 0 8 i hi
    (by decide) (by decide) (by decide) (by omega)
  rw [← hz] at h
  exact h.trans (hit e.V (addr e.blk 8) 16 (le (e.g0[21] ++ e.g0[20])) i hi (by decide))

theorem secondPair (e : Ent) (i : Nat) (hi : i < 16) :
    e.viewAt 9 (addr (addr e.blk 24) i) = some (le (e.g0[23] ++ e.g0[22]) i) :=
  hit (e.viewAt 8) (addr e.blk 24) 16 _ i hi (by decide)

theorem header (e : Ent) (i : Nat) (hi : i < 8) :
    e.viewAt 9 (addr e.blk i) = some (le e.hdr i) := by
  have hz : e.blk = addr e.blk 0 := (BitVec.add_zero _).symm
  have h := miss (e.viewAt 8) e.blk 16 (le (e.g0[23] ++ e.g0[22])) 24 0 i
    (by omega) (by decide) (by decide) (by decide) (by omega)
  rw [← hz] at h
  exact h.trans (hit (e.viewAt 6) e.blk 8 _ i hi (by decide))

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB
