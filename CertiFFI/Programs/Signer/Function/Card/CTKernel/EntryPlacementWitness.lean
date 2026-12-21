/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacement
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcdsaSignEnvelope

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The linked envelope and the BL destination use the same loaded image as the card. -/
theorem witnessPlacement : EnvelopePlacement witnessLayout witnessImage :=
  ⟨Symbols.ctEcdsaSignEnvelope.fits, Symbols.ctEcdsaSignEnvelope.wordsAt, by decide +kernel⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
