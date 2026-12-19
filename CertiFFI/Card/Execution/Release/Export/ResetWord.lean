/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Reset
public import IsaWitness.ModelIface.Step.Export.UserResetObserver
public import IsaWitness.Release.Export.SveV1.Step

public noncomputable section
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry
namespace CertiFFI.Card.Execution.Release.Export.Reset
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

theorem cfgAt_reset (s : State) (va : BitVec 64) :
    cfgAt (resetSeeState s) va = cfgAt s va :=
  SeeScope.cfgAt_See s seeResetValue va

theorem cycleA64Word_reset (s : State) :
    Exception.SvcDecode.cycleA64Word (resetSeeState s) = Exception.SvcDecode.cycleA64Word s :=
  SeeScope.cycleA64Word_See s seeResetValue

end CertiFFI.Card.Execution.Release.Export.Reset
