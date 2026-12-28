/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1BitfieldVal
public import IsaWitness.Release.Export.KitL1BitfieldValDefs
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
open IsaWitness.Release.Export.KitL1 (lowMask64)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.ModelIface.KitBitfieldM
set_option autoImplicit false

-- CORE: the rotation's wrapped-in bits lie above the k-bit field (bit arithmetic).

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
