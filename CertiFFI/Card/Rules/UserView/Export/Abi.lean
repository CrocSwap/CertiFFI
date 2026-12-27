/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi

/-! # `UserView.Export.Abi`: the laws of the EL0 ABI vocabulary (Doug D1743) -/

open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

private theorem addr_add' (p : VA) (q k : Nat) : addr (addr p q) k = addr p (q + k) := by
  simp only [addr, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem readLE_congr' {v v' : View} : ∀ (p : VA) (n : Nat), MemAgree v v' p n →
    readLE v' p n = readLE v p n
  | _, 0, _ => rfl
  | p, n + 1, h => by
    have h0 : v'.mem p = v.mem p := by simpa [addr] using h 0 (by omega)
    have hr : readLE v' (addr p 1) n = readLE v (addr p 1) n :=
      readLE_congr' (addr p 1) n fun k hk => by
        rw [addr_add']; exact h (1 + k) (by omega)
    simp only [readLE, h0, hr]

private theorem preserved_refl' (v : View) : Preserved v v :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩

private theorem ne_ret' {base ret va : VA} {img : Image} (hin : img.InText base va)
    (hr : RetOutside base img ret) : va ≠ ret := by
  rintro rfl; exact hr hin

private theorem start_inText' (base : VA) (img : Image) (h : 0 < img.len) :
    img.InText base (img.start base) :=
  ⟨0, h, by simp [addr]⟩

/-- The laws of the ABI vocabulary. -/
public theorem laws : Laws where
  preserved_refl := preserved_refl'
  preserved_symm h :=
    ⟨fun i a b => (h.1 i a b).symm, h.2.1.symm, fun i a b => (h.2.2.1 i a b).symm,
      h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩
  preserved_trans h₁ h₂ :=
    ⟨fun i a b => (h₂.1 i a b).trans (h₁.1 i a b), h₂.2.1.trans h₁.2.1,
      fun i a b => (h₂.2.2.1 i a b).trans (h₁.2.2.1 i a b), h₂.2.2.2.1.trans h₁.2.2.2.1,
      h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.trans h₁.2.2.2.2.2⟩
  preserved_of_regs hg hsp hv hf hd hs :=
    ⟨fun i a _ => hg i a, hsp, fun i a b => by simp only [View.d, hv i a b], hf, hd, hs⟩
  memAgree_of_eq h _ _ _ _ := by rw [h]
  memAgree_mono h q m hqm k hk := by
    rw [addr_add']; exact h (q + k) (by omega)
  readLE_congr := readLE_congr'
  read64_congr h := by simp only [read64, readLE_congr' _ 8 h]
  readable_congr hm hr h k hk := by rw [hr k hk, hm k hk]; exact h k hk
  codeAt_congr hm hx h := ⟨h.1, fun k hk => by rw [hm k hk, hx k hk]; exact h.2 k hk⟩
  addr_add := addr_add'
  ne_ret_of_inText := ne_ret'
  start_inText := start_inText'
  atEntry_pc_ne_ret h hl := by
    rw [h.1]; exact ne_ret' (start_inText' _ _ hl) h.2.2

instance : Laws := laws

end CertiFFI.Card.Rules.Std.UserView.Abi
