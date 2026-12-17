/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardClosedDefs
public import CertiFFI.Generic.Card.LessThanBitClose
public import OSWitness.Standard.V1Cfg
public import OSWitness.Deploy.V1
public import CertiFFI.Programs.Signer.Interface.Facts
/-!
# CertiFFI.Programs.Signer.Runtime.CardClosed

The CONCRETE lessThanBit claims (Doug D2042/D2045/D2066): instantiations of sve-c's Generic closed
statements (`LessThanBitClose.card_v1C'_closed` / `card_v1C'_launched_closed`: the closed model
instance, `inv := invNoLs64`, `real := Rat`, the five model facts fixed there), at `D :=` the
fixed v1 deployment `signerD` (OSW `v1Deploy` at `chip := gb10Chip F₀`, `agree := gb10Chip_agree`,
`maintains := v1Maintains`; D2052/D2055 form) and `F := SignerFootprint r`. No IsaWitness import
(C-card).

* `card_v1C'_signer`: the component (`card_v1C'`, `CardLtbV1F … ⊥ 0`) at that instance.
* `card_v1C_launched_closed`: the launched headline (`CardLtbV1Launched` at
  `entryPC := r.base + e_entry`, `AtLaunch := ImageAtLaunch r`).

Remaining hypothesis: `TrustV` / `TrustVL` (rows D-TRUSTV / D-TRUSTVL). CONDITIONAL: the
witness AT this instance (`lb = r.base`, `base = r.base + Facts.lessThanBitOff`, `F = SignerFootprint r`) is
pending (a witness state with the signer offsets; reviewer-2 D2049); the generic head
`card_v1C'_launched` is witnessed by `trustVL_nonvacuous` (`TrustVLWitness`).
`SignerFootprint` excludes the rseq `kernelFields`, which contain its `zeroFields` (`rseq_cs`).
-/
@[expose] public noncomputable section
open IsaWitness.Std UserView OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open CertiFFI.Generic.Card CertiFFI.Generic.Card.LessThanBit
open OSWitness.Linux (linuxOS)

namespace CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

/-- The footprint is in the low half (citation condition of the frame card). -/
theorem signerFootprint_lowHalf (r : LaunchRecord) : LowHalfFootprint (SignerFootprint r) :=
  fun _ h => h.1

/-- **The component, concrete**: `card_v1C'_closed` at `D := signerD`, `F := SignerFootprint r`,
the signer's card base `r.base + Facts.lessThanBitOff` and seal offset `Facts.sealOff`. Premise: `TrustV`
(D-TRUSTV). -/
theorem card_v1C'_signer (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop) (img : Abi.Image)
    (hTV : TrustV r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main
      (SignerFootprint r) (r.base + BitVec.ofNat 64 Facts.lessThanBitOff) r.base img Facts.sealOff) :
    type_of% (LessThanBitClose.card_v1C'_closed (D := signerD r path fp F₀ E)
      (F := SignerFootprint r) (r.base + BitVec.ofNat 64 Facts.lessThanBitOff) r.base img Facts.sealOff
      (signerFootprint_lowHalf r) hTV) :=
  LessThanBitClose.card_v1C'_closed (D := signerD r path fp F₀ E) (F := SignerFootprint r)
    (r.base + BitVec.ofNat 64 Facts.lessThanBitOff) r.base img Facts.sealOff (signerFootprint_lowHalf r) hTV

/-- **The launched headline, concrete** (D2042): `card_v1C'_launched_closed` at `D := signerD`,
`F := SignerFootprint r`, launched at `r.base + e_entry` with the signer image. Premise: `TrustVL`
(D-TRUSTVL). CONDITIONAL (see module). -/
theorem card_v1C_launched_closed (r : LaunchRecord) (path : List UInt8)
    (fp : State → List Buffer) (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop)
    (img : Abi.Image)
    (hTV : TrustVL r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main
      (SignerFootprint r) (r.base + BitVec.ofNat 64 Facts.lessThanBitOff) r.base img Facts.sealOff
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r)) :
    type_of% (LessThanBitClose.card_v1C'_launched_closed (D := signerD r path fp F₀ E)
      (F := SignerFootprint r) (entryPC := r.base + BitVec.ofNat 64 SignerImage.entryOff)
      (AtLaunch := ImageAtLaunch r) (r.base + BitVec.ofNat 64 Facts.lessThanBitOff) r.base img Facts.sealOff
      (signerFootprint_lowHalf r) hTV) :=
  LessThanBitClose.card_v1C'_launched_closed (D := signerD r path fp F₀ E)
    (F := SignerFootprint r) (entryPC := r.base + BitVec.ofNat 64 SignerImage.entryOff)
    (AtLaunch := ImageAtLaunch r) (r.base + BitVec.ofNat 64 Facts.lessThanBitOff) r.base img Facts.sealOff
    (signerFootprint_lowHalf r) hTV

end CertiFFI.Programs.Signer.Runtime
