/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
set_option autoImplicit false

/-- The bound on every label's public registers: `cyclePubP` and one extra entry, the BTI
guarded-page flag `InGuardedPage` (`pubBound_extra`). The fetch rewrites it every cycle from the
PC's page attributes, a public translation of the public `PC`, so it is not a data value; the
landed card label `CT0LdpCard.pubW` already contains it, and the walk-register congruence
`walkRegsEqHDE_of_agree_debugOff` takes it public. -/
noncomputable def pubBound : List Loc := cyclePubP ++ [.bBool .InGuardedPage]

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6
