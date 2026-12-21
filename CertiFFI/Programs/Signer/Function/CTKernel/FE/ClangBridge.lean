/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec

/-! Algebraic bridge lemmas connecting the exact AArch64 instruction idioms emitted by
`clang 23.1.0` for `ct_fe.c` (`cmov`, `norm`, `add`, `sub`, `rev64`) to `FE.Spec` and
`CertiFFI.Math.{Limbs4,PseudoMersenne256}`. Pure algebra, standard axioms only. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Math.Limbs4
open CertiFFI.Math.PseudoMersenne256
set_option autoImplicit false

/-- `ct_fe_cmov` clang idiom: `neg x11, x8; sub x8, x8, #1; and/and/orr` equals `maskSelect64`. -/
theorem cmov_clang_eq (r a flag : BitVec 64) :
    let b := flag &&& 1#64
    (a &&& (0#64 - b)) ||| (r &&& (b - 1#64)) = maskSelect64 r a (0#64 - b) := by
  dsimp only
  have hbit : (flag &&& 1#64) = 0#64 ∨ (flag &&& 1#64) = 1#64 := by
    cases h0 : flag[0]
    · left
      apply BitVec.eq_of_getElem_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [h0]
      · simp [hi0]
    · right
      apply BitVec.eq_of_getElem_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [h0]
      · simp [hi0]
  rcases hbit with h0 | h1
  · rw [h0, show (0#64 : BitVec 64) - 0#64 = 0#64 by decide, maskSelect64_zero,
        show (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 by decide,
        BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]
  · rw [h1, show (0#64 : BitVec 64) - 1#64 = -1#64 by decide, maskSelect64_allOnes,
        show (-1#64 : BitVec 64) = BitVec.allOnes 64 by decide,
        show (1#64 : BitVec 64) - 1#64 = 0#64 by decide,
        BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

/-- `ct_fe_norm` clang idiom: `add4C r feC64` + `cset`/`cinc -1`/`neg` select equals `feNorm r`. -/
theorem norm_clang_eq (r : Limbs4) :
    let feC64 := BitVec.ofNat 64 feC
    let t := add4C r feC64
    let carry : BitVec 64 := if t.2 = 0 then 0#64 else 1#64
    cmov r t.1 carry = feNorm r := by
  dsimp only
  have hc64 : (BitVec.ofNat 64 feC).toNat = feC := by decide
  have hv := add4C_val r (BitVec.ofNat 64 feC)
  rw [hc64] at hv
  have hlt := (add4C r (BitVec.ofNat 64 feC)).1.val_lt
  have hc_le : (add4C r (BitVec.ofNat 64 feC)).2 ≤ 1 := add4_cout_le _ _
  have h1 : (add4C r (BitVec.ofNat 64 feC)).1 = Limbs4.ofNat (r.val + feC) := by
    rw [add4C_eq_ofNat, hc64]
  have h2 : (add4C r (BitVec.ofNat 64 feC)).2 = 0 ↔ ¬ (r.val + feC ≥ 2^256) := by omega
  unfold feNorm norm
  rw [h1]
  by_cases hge : r.val + feC ≥ 2^256
  · have hne : (add4C r (BitVec.ofNat 64 feC)).2 ≠ 0 := fun h => (h2.mp h) hge
    simp only [hge, hne, ↓reduceIte]
  · have hz : (add4C r (BitVec.ofNat 64 feC)).2 = 0 := h2.mpr hge
    simp only [hge, hz, ↓reduceIte]

/-- `ct_fe_add` clang idiom: `add4 a b` + `add4C (if carry=0 then 0 else feC64)` + `feNorm` equals `feAdd a b`. -/
theorem add_clang_eq (a b : Limbs4) :
    let s := add4 a b
    let u := add4C s.1 (if s.2 = 0 then 0#64 else BitVec.ofNat 64 feC)
    feNorm u.1 = feAdd a b := by
  dsimp only
  have hs := add4_eq_ofNat a b
  have hc64 : (BitVec.ofNat 64 feC).toNat = feC := by decide
  rw [add4C_eq_ofNat, hs.1, hs.2, Limbs4.val_ofNat]
  unfold feAdd addMod
  congr 1; congr 1
  split
  · rename_i hge
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hc64]
  · rename_i hlt
    simp only [↓reduceIte, show (0#64 : BitVec 64).toNat = 0 by decide]

/-- `ct_fe_sub` clang idiom: `sub4 a b` + `sub4C (if bw=0 then 0 else feC64)` + `feNorm` equals `feSub a b`
on canonical inputs. -/
theorem sub_clang_eq {a b : Limbs4} (ha : FeCanonical a) (hb : FeCanonical b) :
    let d := sub4 a b
    let u := sub4C d.1 (if d.2 = 0 then 0#64 else BitVec.ofNat 64 feC)
    feNorm u.1 = feSub a b := by
  dsimp only
  have hd := sub4_eq_ofNat a b
  have hc64 : (BitVec.ofNat 64 feC).toNat = feC := by decide
  have hpc : modulus feC + feC = 2^256 := feP_add_feC
  unfold FeCanonical Canonical at ha hb
  unfold feSub subMod
  apply congrArg feNorm
  apply Limbs4.eq_of_val_eq
  rw [hd.1, hd.2, Limbs4.val_ofNat]
  by_cases hlt : a.val < b.val
  · simp only [hlt, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    have hsub := sub4C_val (Limbs4.ofNat (a.val + 2^256 - b.val)) (BitVec.ofNat 64 feC)
    have hlt_u := (sub4C (Limbs4.ofNat (a.val + 2^256 - b.val)) (BitVec.ofNat 64 feC)).1.val_lt
    have hbw_u : (sub4C (Limbs4.ofNat (a.val + 2^256 - b.val)) (BitVec.ofNat 64 feC)).2 ≤ 1 :=
      sub4_bw_le _ _
    rw [Limbs4.val_ofNat, hc64, Nat.mod_eq_of_lt (by omega : a.val + 2^256 - b.val < 2^256)] at hsub
    rw [Nat.mod_eq_of_lt (by omega : a.val + 2^256 - b.val - feC < 2^256)]
    omega
  · simp only [hlt, ↓reduceIte]
    have hsub := sub4C_val (Limbs4.ofNat (a.val - b.val)) 0#64
    have hlt_u := (sub4C (Limbs4.ofNat (a.val - b.val)) 0#64).1.val_lt
    have hbw_u : (sub4C (Limbs4.ofNat (a.val - b.val)) 0#64).2 ≤ 1 := sub4_bw_le _ _
    rw [Limbs4.val_ofNat, show (0#64 : BitVec 64).toNat = 0 by decide,
        Nat.mod_eq_of_lt (by omega : a.val - b.val < 2^256)] at hsub
    rw [Nat.mod_eq_of_lt (by omega : a.val - b.val < 2^256)]
    omega

/-- 64-bit byte-reversal (`REV` X64) on a little-endian 8-byte load equals `be64OfBytes`. -/
def rev64 (v : BitVec 64) : BitVec 64 :=
  (BitVec.setWidth 64 (v.extractLsb' 0 8) <<< 56) |||
  (BitVec.setWidth 64 (v.extractLsb' 8 8) <<< 48) |||
  (BitVec.setWidth 64 (v.extractLsb' 16 8) <<< 40) |||
  (BitVec.setWidth 64 (v.extractLsb' 24 8) <<< 32) |||
  (BitVec.setWidth 64 (v.extractLsb' 32 8) <<< 24) |||
  (BitVec.setWidth 64 (v.extractLsb' 40 8) <<< 16) |||
  (BitVec.setWidth 64 (v.extractLsb' 48 8) <<< 8)  |||
   BitVec.setWidth 64 (v.extractLsb' 56 8)

theorem rev64_eq_be64OfBytes (b : Nat → BitVec 8) (off : Nat) (v : BitVec 64)
    (hv : ∀ j < 8, v.extractLsb' (8 * j) 8 = b (off + j)) :
    rev64 v = be64OfBytes b off := by
  unfold rev64 be64OfBytes
  rw [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide),
      hv 4 (by decide), hv 5 (by decide), hv 6 (by decide), hv 7 (by decide)]

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
