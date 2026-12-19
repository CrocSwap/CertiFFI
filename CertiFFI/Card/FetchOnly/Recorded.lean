/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.FetchOnly
public import OSWitness.Deploy.MemLink.Interface
public section
namespace CertiFFI.Card.FetchOnly
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open OSWitness.Machine OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
open ArmFull.Functions
set_option autoImplicit false

/-- A logged fetch-only cycle. The caller must establish the supplied single-thread predicate. -/
@[expose] def Recorded (real : Type) [Sail.SailReal real] (single : Prop) (c : CycleObs) : Prop :=
  c.trace.singleThreaded = single ∧
  HwISA (__TopLevel (real := real) ()) c.trace (resetSeeV42 c.pre) c.trace.mem ∧
  withMem c.post.mem (__TopLevel (real := real) ()
    {resetSeeV42 c.pre with mem := c.trace.mem}) = .ok () c.post ∧
  ∀ e ∈ c.trace.log, Thread.InRange e ∧ CertiFFI.Card.Rules.Std.MemModel.Bridge.FetchOnly e

end CertiFFI.Card.FetchOnly
