/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Start
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Sys

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKitV2
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2 (stS)

abbrev fa : Translate.Access := ⟨true, false, false, true⟩

/-- `stS`'s configuration (lower half). -/
noncomputable abbrev c0 : Cfg :=
  (cfgAt stS 0#64).get (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.total 0#64)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKitV2
