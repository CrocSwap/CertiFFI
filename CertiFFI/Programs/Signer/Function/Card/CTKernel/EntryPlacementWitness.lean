/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacement
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Load
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcdsaSignEnvelope

@[expose] public noncomputable section
variable [CertiFFI.Programs.Signer.Function.Card.CTKernel.Load]
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The linked envelope and the BL destination use the same loaded image as the card. -/
theorem witnessPlacement : EnvelopePlacement Load.layout witnessImage :=
  ⟨Symbols.ctEcdsaSignEnvelope.fits, Symbols.ctEcdsaSignEnvelope.wordsAt, by
    have inner : innerBase Load.layout + CTKernel.Gen.CtEcdsaSignInner.entry =
        Load.layout.textBase + BitVec.ofNat 64 Load.layout.innerOff := by
      unfold innerBase
      rw [BitVec.sub_add_cancel]
    unfold CTKernel.Gen.CtEcdsaSignEnvelopeBlocks.pcAt CTKernel.Gen.CtEcdsaSignInnerBlocks.pcAt
    rw [envPlace, inner, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Load.destination (src := witnessLayout.envOff + 4 * 7) (dst := witnessLayout.innerOff + 4 * 0)
      (by decide +kernel)⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
