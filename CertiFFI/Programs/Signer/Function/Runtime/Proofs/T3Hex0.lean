/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3HexCheck
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerImage
public import CertiFFI.Programs.Signer.Function.Card.T3N.Steps

public section
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch SignerImage
set_option autoImplicit false
namespace EntryHex
set_option maxHeartbeats 3500000 in
theorem first : Good codeByte s1c0 1280 48 := by
  unfold s1c0
  iterate 47 refine cat ?_ (leaf (by decide +kernel))
  exact leaf (by decide +kernel)

end EntryHex

end CertiFFI.Programs.Signer.Runtime.T3
