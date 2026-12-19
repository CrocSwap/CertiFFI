/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- The EL0 fetch access of `el0FetchPA?`. -/
def fetchAcc : Access := { fetch := true, read := false, write := false, aligned := true }

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
