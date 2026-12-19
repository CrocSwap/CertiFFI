/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked3 : block 3 = true := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode
