/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit18
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness

/-- CT0's feature vector with FEAT_MTE4, FEAT_PAuth2, FEAT_LS64 and FEAT_LS64_V set. -/
abbrev featM : Vector Bool 259 :=
  (((regsK.FeatureImpl.set 191 true).set 151 true).set 157 true).set 159 true

/-- `stK true` with `featM`. -/
abbrev stM : State := { stK true with regs := { regsK with FeatureImpl := featM } }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit18
