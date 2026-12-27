/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessStart
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessSys
public import CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
public import CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness (stS)

abbrev fa : Translate.Access := ⟨true, false, false, true⟩

/-- `stS`'s configuration (lower half). -/
noncomputable abbrev c0 : Cfg :=
  (cfgAt stS 0#64).get (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.total 0#64)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6
