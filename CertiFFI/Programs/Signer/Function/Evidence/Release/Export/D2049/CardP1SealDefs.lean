/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2Start
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2Sys
public import CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1Seal
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2

/-- The data read access. -/
abbrev rdAcc : Access := { fetch := false, read := true, write := false, aligned := true }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1Seal
