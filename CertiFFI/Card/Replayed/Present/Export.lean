/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Present.Rules
import CertiFFI.Card.Replayed.Present.C05
set_option maxRecDepth 100000 in
#present_direct_check ArmFull.Functions.__TopLevel 11725

public section
/-! The presence property for the top-level instruction. The check fails if a
function of its call order has no proof. -/
namespace CertiFFI.Card.Replayed.Present
theorem topLevel {real : Type} [Sail.SailReal real] (x : Unit) :
    ReadsPresent (ArmFull.Functions.__TopLevel (real := real) x) :=
  Direct.F.ArmFull.Functions.__TopLevel (real := real) x
end CertiFFI.Card.Replayed.Present
