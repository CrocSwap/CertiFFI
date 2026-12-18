/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.T3NLaunchOff
public import IsaWitness.Release.Export.T3NBegin
public import OSWitness.Deploy.MemLink.Interface

public section
namespace CertiFFI.Generic.Card.T3N
open IsaWitness.Release.Export.T3NLaunch
open IsaWitness.Std (State)
open OSWitness.Machine
set_option autoImplicit false

theorem step_run {real : Type} [Sail.SailReal real] {s t : State} (h : Step real s t) :
    SailCycleV42 real s t := h.run.1

end CertiFFI.Generic.Card.T3N
