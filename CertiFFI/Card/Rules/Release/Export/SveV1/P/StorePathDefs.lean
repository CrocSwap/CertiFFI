/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Cycle.Export.InstructionData.EpilogueConditions
public import IsaWitness.ModelIface.Step.Export.InstructionData.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Step.Export.InstructionData.Decode.Outcome.Internal.Outcome

public section
open IsaWitness.ModelIface.Model

open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.UserView

set_option autoImplicit false

@[expose] def StoreOutcome (m : SailM Unit) (s : State) : Prop :=
  AvoidsSErrorAt m s ∧ Decode.NoSee (m s) ∧
    CycleOutcomeReady CycleExecReady CycleEpilogueReady (m s)

@[expose] def StoreTerminal (m : SailM Unit) (s : State) : Prop :=
  NoME m s ∧ Decode.NoSee (m s) ∧ KeepsBtt m s

end CertiFFI.Card.Rules.Std.SveV1
