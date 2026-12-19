/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleComponent
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosed
import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Seal

/- Type checks for the two existing signer results and the guarded
consequence. The argument is the still-open proof target. -/
namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.MemLink
open IsaWitness.Std.MemModel
open IsaWitness.Std (State)
set_option autoImplicit false

example (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop)
    (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image) (C : ChipMemConfig) (P : CycleProj)
    (bits : Nat)
    (h : RunTrustL Rat (signerD r path fp F₀ E) r.tidOf r.main (signerImage r img)
      r.base C P (SealedK ⟨[SealFacts.filterWords]⟩ (r.tidOf r.main)) (T3.layout r bits)
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r)) :
    (type_of% (card_v1C_launched_closed r path fp F₀ E img h.trustVL)) ∧
    (type_of% (card_v1C'_signer r path fp F₀ E img h.toRunTrust.trustV)) ∧
    TrustVLNC r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main
      (SignerFootprint r) (r.base + BitVec.ofNat 64 Facts.lessThanBitOff) r.base img Facts.sealOff
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r) :=
  ⟨card_generic_launched (signerImage r img) r.base C P
     (signerFootprint_lowHalf r) h,
   card_generic (signerImage r img) r.base C P
     (signerFootprint_lowHalf r) h.toRunTrust,
   h.trustVLNC⟩

end CertiFFI.Programs.Signer.Runtime
