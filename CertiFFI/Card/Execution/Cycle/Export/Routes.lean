/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Cycle.Export.UserSysCacheM11
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Release.Export.Proof.Effects.RetryNoDataV3
public import IsaWitness.Cycle.Export.S3SeeRetryInv

/-!
# [X] User Lane L2 routes, S3Ready/SeeRetry, and SysCache exports (D1043, M9+M10+M11)

Exports:
- M9 `ErrorOrder` (`Prog.Returns`, `Prog.ErrorQuiet`, `prog_errorQuiet_args`,
  `Prog.returns_of_nil`, `see_disjoint_projection`, `ErrorOrder.quiet`)
- M10 retry result for the selected inventory.
- M11 `SysCache` (`Tlb`, `TlbiDecode`, `TlbErrata`)
-/

open IsaWitness.Release.Export.Proof.Effects (seeRaised_events)
namespace CertiFFI.Card.Execution.Cycle.Export.Routes
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Effects.Prog (
  Returns
  ErrorQuiet
  returns_of_nil
)
export IsaWitness.Cycle.Proof.User.Effects (
  prog_errorQuiet_args
  see_disjoint_projection
)
export IsaWitness.Cycle.Proof.User.Effects.ErrorOrder (
  quiet
)
export IsaWitness.Release.Export.Proof.Effects (seeRaised_events)
export IsaWitness.Cycle.Proof.S3V2.SeeRetry (
  s3_partSeeRetryV2_proved
)
end

end CertiFFI.Card.Execution.Cycle.Export.Routes
