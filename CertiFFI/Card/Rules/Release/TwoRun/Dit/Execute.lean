/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunDitExecute
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Outcome.Internal.Outcome
public import IsaWitness.Release.Export.TwoRunDitDecode
open IsaWitness.Release.TwoRun.Dit (Op quiet)
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Decode.MissingSys
open IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
set_option autoImplicit false
set_option maxRecDepth 8192
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

theorem noEvents (o : Op) (s : State) : Leak.eventDelta s (o.result s) = [] := by
  simp [Leak.eventDelta, (quiet o s).1]

end CertiFFI.Card.Rules.Release.TwoRun.Dit
