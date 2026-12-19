/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Forms.InstructionFields

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsWitness
open IsaWitness.Forms.Impl
set_option autoImplicit false

/-- Word 0 of the card: `LDP x8, x11, [x1, #8]`. -/
def w0 : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsWitness
