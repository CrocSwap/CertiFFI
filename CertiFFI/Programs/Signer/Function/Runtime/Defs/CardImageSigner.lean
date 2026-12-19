/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParams
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardClosedDefs
public import CertiFFI.Programs.Signer.Interface.Facts

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

/-- D2311 I1. Keep the ABI image parameter of both existing CardClosed
heads. The run position is the return from v1_seal (postSealRootOff),
distinct from the frame marker after the later call to sign (sealOff).
The footprint depends on the launch record's vvar and rseq placement. -/
def signerImage (r : LaunchRecord) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image) : CardImage where
  img := img
  cardOff := Facts.lessThanBitOff
  sealOff := Facts.sealOff
  sealRetOff := Facts.postSealRootOff
  F := fun _ => SignerFootprint r

end CertiFFI.Programs.Signer.Runtime
