/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.NextProgress
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Keeps

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
set_option autoImplicit false

/-- `MP` and what the hops keep from the entry `s0`. -/
def MH (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop :=
  MP e s0 k s ∧ Step.Keeps (seeReset s0) (seeReset s)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
