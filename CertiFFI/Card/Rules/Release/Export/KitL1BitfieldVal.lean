/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Bitfield
public import IsaWitness.ModelIface.Arch.Export.KitBitfieldM
/-!
# IsaWitness.Release.Export.KitL1BitfieldVal

Cards 2 P5 (Doug D2034, Plan 2 prep): explicit 64-bit values of `Forms.Bitfield.result` for the
bitfield aliases, for card postconditions. Each lemma takes the decoded masks as hypotheses
(`tm = lowMask64 k`, `wm &&& tm = tm`, ...), which card-gen decides per word from
`Forms.Bitfield.masks x` (as `SvebCardKit.U.ux_masks` does); the field-to-`R`/`S` reading is
`writeResult`'s (`R = immr`, `S = imms`).

* `lowMask64 k`: the low `k` bits set; `getElem_lowMask64`.
* `ubfx64`: UBFM (`extend = false`, `inzero = true`) with `R + k ≤ 64` is
  `(src >>> R) &&& lowMask64 k` (UBFX `#R, #k`); `lsr64`: at `k = 64 - R` it is `src >>> R`
  (LSR (immediate)).
* `sbfx64`: SBFM (`extend = true`, `inzero = true`) with sign index `S = R + k - 1` is the same
  field with bit `S` replicated above it (SBFX `#R, #k`; ASR at `k = 64 - R`).
* `bfi64`: BFM (`extend = false`, `inzero = false`) with `wm = lowMask64 w <<< lsb` (`0 < w`)
  inside `tm` (`wm &&& tm = wm`) and `R = 64 - lsb` is `(dst &&& ~~~wm) ||| ((src <<< lsb) &&& wm)`
  (BFI `#lsb, #w`).
* `lsr64_masks`, `ubfx64_masks`, `bfi64_masks`: the mask premises decided at real encodings.
-/
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.ModelIface.KitBitfieldM
set_option autoImplicit false

/-- The low `k` bits set (for `k ≤ 64`). -/
def lowMask64 (k : Nat) : BitVec 64 := BitVec.allOnes 64 >>> (64 - k)

theorem getElem_lowMask64 (k i : Nat) (hk : k ≤ 64) (hi : i < 64) :
    (lowMask64 k)[i] = decide (i < k) := by
  simp only [lowMask64, BitVec.getElem_ushiftRight, BitVec.getLsbD_allOnes]
  by_cases h : i < k <;> simp [h] <;> omega

/-- UBFM at a zero destination: the rotated source under both masks. -/
theorem ubfm_result (dst src : BitVec 64) (R S : Nat) (wm tm : BitVec 64) :
    Forms.Bitfield.result false true dst src R S wm tm = ROR src R &&& wm &&& tm := by
  simp [Forms.Bitfield.result]

-- CORE: the rotation's wrapped-in bits lie above the k-bit field (bit arithmetic).
theorem ror_field (src : BitVec 64) (R k : Nat) (hR : R < 64) (hk : R + k ≤ 64) :
    ROR src R &&& lowMask64 k = (src >>> R) &&& lowMask64 k := by
  rcases Nat.eq_zero_or_pos R with h0 | h0
  · subst h0; rw [ror64_zero]; simp
  · rw [ror64 src R h0 hR]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, getElem_lowMask64 k i (by omega) hi,
      BitVec.getElem_shiftLeft]
    by_cases hik : i < k
    · have : i < 64 - R := by omega
      simp [hik, this]
    · simp [hik]

theorem ubfx64 (dst src : BitVec 64) (R S k : Nat) (wm tm : BitVec 64) (hR : R < 64)
    (hk : R + k ≤ 64) (ht : tm = lowMask64 k) (hwt : wm &&& tm = tm) :
    Forms.Bitfield.result false true dst src R S wm tm = (src >>> R) &&& lowMask64 k := by
  rw [ubfm_result, BitVec.and_assoc, hwt, ht, ror_field src R k hR hk]

theorem lsr64 (dst src : BitVec 64) (R S : Nat) (wm tm : BitVec 64) (hR : R < 64)
    (ht : tm = lowMask64 (64 - R)) (hwt : wm &&& tm = tm) :
    Forms.Bitfield.result false true dst src R S wm tm = src >>> R := by
  rw [ubfx64 dst src R S (64 - R) wm tm hR (by omega) ht hwt]
  ext i hi
  simp only [BitVec.getElem_and, getElem_lowMask64 (64 - R) i (by omega) hi,
    BitVec.getElem_ushiftRight]
  by_cases h : i < 64 - R
  · simp [h]
  · simp [h]; exact BitVec.getLsbD_of_ge src _ (by omega)

theorem sbfx64 (dst src : BitVec 64) (R S k : Nat) (wm tm : BitVec 64) (hR : R < 64)
    (hk : R + k ≤ 64) (hS : S = R + k - 1) (ht : tm = lowMask64 k)
    (hwt : wm &&& tm = tm) :
    Forms.Bitfield.result true true dst src R S wm tm =
      ((src >>> R) &&& lowMask64 k) |||
        (if src.getLsbD S then ~~~lowMask64 k else 0#64) := by
  have hS64 : S < 64 := by omega
  simp only [Forms.Bitfield.result, ite_true]
  rw [signRep64 src S hS64]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.zero_and, BitVec.zero_or]
  rw [BitVec.and_assoc (ROR src R), hwt, ht, ror_field src R k hR hk]
  cases src.getLsbD S
  · simp
  · simp only [ite_true, BitVec.allOnes_and]
    exact BitVec.or_comm _ _

theorem bfi64 (dst src : BitVec 64) (R S lsb w : Nat) (wm tm : BitVec 64) (hl : 0 < lsb)
    (hw0 : 0 < w) (hlw : lsb + w ≤ 64) (hR : R = 64 - lsb) (hwt : wm &&& tm = wm)
    (hw : wm = lowMask64 w <<< lsb) :
    Forms.Bitfield.result false false dst src R S wm tm =
      (dst &&& ~~~wm) ||| ((src <<< lsb) &&& wm) := by
  have hrot : ROR src R &&& wm = (src <<< lsb) &&& wm := by
    rw [hR, ror64 src (64 - lsb) (by omega) (by omega)]
    have e : 64 - (64 - lsb) = lsb := by omega
    rw [e, hw]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      BitVec.getElem_ushiftRight]
    by_cases hil : i < lsb
    · simp [hil]
    · have h1 : i - lsb < 64 := by omega
      have h2 : 64 ≤ 64 - lsb + i := by omega
      simp [hil, getElem_lowMask64 w (i - lsb) (by omega) h1, BitVec.getLsbD_of_ge src _ h2]
  simp only [Forms.Bitfield.result, Bool.false_eq_true, ite_false]
  rw [hrot]
  ext i hi
  have hb := congrArg (fun v : BitVec 64 => v[i]) hwt
  revert hb
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases wm[i] <;> cases tm[i] <;> cases dst[i] <;> cases (src <<< lsb)[i] <;> simp

/-! ## Non-vacuity: the mask premises hold at real encodings (`decide`, from the model's
`Forms.Bitfield.masks`). Fields are `⟨sf, N, immr, imms, Rn, Rd⟩`. -/

/-- `lsr x16, x16, #32` (UBFM, `immr = 32`, `imms = 63`): `lsr64`'s premises at `R = 32`. -/
theorem lsr64_masks :
    (Forms.Bitfield.masks ⟨1#1, 1#1, 32#6, 63#6, 16#5, 16#5⟩).map
        (fun p => (p.1.toNat &&& p.2.toNat == p.2.toNat, p.2.toNat == (lowMask64 32).toNat)) =
      some (true, true) := by
  decide +kernel

/-- `ubfx`/`sbfx x0, x1, #8, #16` (`immr = 8`, `imms = 23`): `ubfx64`/`sbfx64`'s premises at
`R = 8`, `k = 16` (`S = 23 = R + k - 1`). -/
theorem ubfx64_masks :
    (Forms.Bitfield.masks ⟨1#1, 1#1, 8#6, 23#6, 1#5, 0#5⟩).map
        (fun p => (p.1.toNat &&& p.2.toNat == p.2.toNat, p.2.toNat == (lowMask64 16).toNat)) =
      some (true, true) := by
  decide +kernel

/-- `bfi x0, x1, #8, #16` (BFM, `immr = 56 = 64 - 8`, `imms = 15`): `bfi64`'s premises at
`lsb = 8`, `w = 16` (here `tm` is the low 24 bits, not all ones). -/
theorem bfi64_masks :
    (Forms.Bitfield.masks ⟨1#1, 1#1, 56#6, 15#6, 1#5, 0#5⟩).map
        (fun p => (p.1.toNat &&& p.2.toNat == p.1.toNat,
          p.1.toNat == (lowMask64 16 <<< 8).toNat)) =
      some (true, true) := by
  decide +kernel

end CertiFFI.Card.Rules.Release.Export.KitL1
