/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB.Block

/-! The comparison operand at the ABI view, read from the stores of segment B. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std.UserView.Abi IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (le)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push (le_app_lo le_app_hi)
set_option autoImplicit false

theorem readLimb (v : View) (p w : VA) (h : ∀ i < 8, v.mem (addr p i) = some (le w i)) :
    readLE v p 8 = some w.toNat := by
  have hr := CertiFFI.Card.Rules.Release.Export.SvebAbiView.readLE_of_bytes w v 8 0 p (by simpa only [Nat.zero_add] using h)
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt w.isLt] using hr

private theorem pairRead (v : View) (p x y : VA)
    (h : ∀ i < 16, v.mem (addr p i) = some (le (y ++ x) i)) :
    readLE v p 8 = some x.toNat ∧ readLE v (addr p 8) 8 = some y.toNat := by
  constructor
  · apply readLimb
    intro i hi
    rw [h _ (by omega), le_app_lo _ _ _ hi]
  · apply readLimb
    intro i hi
    have eq : addr (addr p 8) i = addr p (8 + i) := by
      unfold addr
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [eq, h _ (by omega), le_app_hi _ _ _ hi]

private theorem untag (e : Ent) (hok : e.Ok) (n i : Nat) (hn : n ≤ 24) (hi : i < 16) :
    KitMem.Untagged (addr (addr e.blk n) i) := by
  apply KitMem.Untagged.of_lt
  have := hok.blkLo
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem blockRead (e : Ent) (hok : e.Ok) (v : View)
    (hv : ∀ x, KitMem.Untagged x → v.mem x = e.viewAt 9 x) :
    readLE v e.blk 8 = some e.hdr.toNat ∧
    readLE v (addr e.blk 8) 8 = some e.g0[20].toNat ∧
    readLE v (addr e.blk 16) 8 = some e.g0[21].toNat ∧
    readLE v (addr e.blk 24) 8 = some e.g0[22].toNat ∧
    readLE v (addr e.blk 32) 8 = some e.g0[23].toNat := by
  have lo := pairRead v (addr e.blk 8) e.g0[20] e.g0[21] fun i hi =>
    (hv _ (untag e hok 8 i (by decide) hi)).trans (firstPair e i hi)
  have top := pairRead v (addr e.blk 24) e.g0[22] e.g0[23] fun i hi =>
    (hv _ (untag e hok 24 i (by decide) hi)).trans (secondPair e i hi)
  have eq (n : Nat) : addr (addr e.blk n) 8 = addr e.blk (n + 8) := by
    unfold addr
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [eq] at lo top
  refine ⟨readLimb _ _ _ ?_, lo.1, lo.2, top⟩
  intro i hi
  have hu := untag e hok 0 i (by decide) (by omega)
  rw [show addr e.blk 0 = e.blk from BitVec.add_zero _] at hu
  exact (hv _ hu).trans (header e i hi)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB
