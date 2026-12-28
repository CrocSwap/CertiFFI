/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsFrame
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness
public import CertiFFI.Card.Bridge.Release.Export.UserSplitAfter

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit2
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export

/-- The all-zero ABI view (every byte mapped to 0). -/
def zeroView : IsaWitness.Std.UserView.Abi.View :=
  ⟨0#64, 0#64, fun _ => 0#64, fun _ => 0#128, 0#64, 0#1, 0#1, fun _ => some 0#8, fun _ => true,
    fun _ => true⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit2
