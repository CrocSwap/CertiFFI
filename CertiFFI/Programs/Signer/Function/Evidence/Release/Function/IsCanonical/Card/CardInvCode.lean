/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Rules.Release.Export.KitPie
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
set_option autoImplicit false

/-- The card's code images at load base `lb`: each `(link, len, img)` in place. -/
def CodeInv (lb : BitVec 64) (imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))) (s : State) :
    Prop :=
  ∀ r ∈ imgs, Step.CodeImg (seeReset s) (CertiFFI.Card.Rules.Release.Export.KitPie.atB lb r.1) r.2.1 r.2.2

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card
