/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Chip.Interface.GB10

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessX
open IsaWitness.Chip.GB10 (gb10)
set_option autoImplicit false

/-- GB10 PE 5, a Cortex-X925. -/
def x925Pe : Fin gb10.peCount := ⟨5, by decide⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessX
