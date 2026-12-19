/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
/-!
# OsMaintainedSeeResetWitness: `osMaintained_seeReset` at a real state (D2049)

The four hypotheses of `osMaintained_seeReset` hold together at CT0's card entry state
`LtbCt0Witness.stK k`, each discharged by the existing `stK` facts (`maintained`, `chip`, `user`),
and the conclusion is the premises at `seeReset (stK k)`.
-/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.OsMaintainedSeeReset
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option autoImplicit false

/-- **D2049 witness.** `osMaintained_seeReset` applied at `stK k`, no hypothesis assumed. -/
theorem osMaintained_seeReset_nonvacuous (k : Bool) :
    OsMaintainedPremises (seeReset (stK k)) :=
  CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset.osMaintained_seeReset (maintained k)
    ⟨(user k).el0, (user k).aarch64, (chip k).noAArch32Above, (chip k).aa64el0⟩ (user k)
    (chip k).nonSecure

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.OsMaintainedSeeReset
