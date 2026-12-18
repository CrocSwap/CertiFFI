/- SPDX-License-Identifier: Apache-2.0 -/
-- D2311 §4 elaboration test only. No citable signer claim. M6/C17 open.
import CertiFFI.Generic.Card.LessThanBit.CardGeneric
import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosed

namespace CertiFFI.Programs.Signer.Runtime
open IsaWitness.Std UserView OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open CertiFFI.Generic.Card.LessThanBit OSWitness.Linux OSWitness.Deploy.MemLink
open IsaWitness.Std.MemModel
set_option autoImplicit false

variable (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
  (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop) (img : Abi.Image)
  (C : ChipMemConfig) (P : CycleProj) (SealK : LinuxK → Prop) (AL : AllocLayout)

/-- The component at the current signerD, including gb10Chip F₀. -/
theorem card_signer_gb10
    (h : RunTrust Rat (signerD r path fp F₀ E) r.tidOf r.main (signerImage r img)
      r.base C P SealK AL) :
    type_of% (card_generic (signerImage r img) r.base C P (signerFootprint_lowHalf r) h) :=
  card_generic (signerImage r img) r.base C P (signerFootprint_lowHalf r) h

/-- Launch pin at the same entry point and on the same view as the card. -/
theorem card_signer_gb10_launched
    (h : RunTrustL Rat (signerD r path fp F₀ E) r.tidOf r.main (signerImage r img)
      r.base C P SealK AL (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r)) :
    type_of% (card_generic_launched (signerImage r img) r.base C P (signerFootprint_lowHalf r) h) :=
  card_generic_launched (signerImage r img) r.base C P (signerFootprint_lowHalf r) h

-- Extract the proposition after the final premise without assuming that
-- premise. A dependent conclusion would not have this arrow shape.
private def conclusion {A B : Prop} (_ : A → B) : Prop := B

theorem card_signer_gb10_eq :
    conclusion (card_signer_gb10 r path fp F₀ E img C P SealK AL) =
    conclusion (card_v1C'_signer r path fp F₀ E img) := rfl

theorem card_signer_gb10_launched_eq :
    conclusion (card_signer_gb10_launched r path fp F₀ E img C P SealK AL) =
    conclusion (card_v1C_launched_closed r path fp F₀ E img) := rfl

end CertiFFI.Programs.Signer.Runtime
