/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame

/-!
# `IsaWitness.Release.Export.CT0EpilogueCard`: epilogue readiness at a user state (D2122 T6 (2c))

`epilogueReady_of_off`: with `Debug.Off` (sample idle, software step off), `Debug.UserCtx`
(EL0, AArch64 below and above) and the chip's `NonSecureCycle` (RME off, EL3 present, `SCR_EL3.NS`
set), the cycle epilogue is ready (`StepInt.CycleEpilogueReady`). This gives the CT0 card's T6
`hready` obligation, with `NonSecureCycle` carried from the entry `ChipPremises.nonSecure`. The
proof unfolds the epilogue predicates through their `Iff.rfl` pins under the closed step supplier.
Not a CT0 claim.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0EpilogueCard
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

/-- **T6 (2c).** A user state with debug off and a nonsecure cycle configuration is ready for the
cycle epilogue. -/
theorem epilogueReady_of_off {s : State} (off : Debug.Off s) (user : Debug.UserCtx s)
    (ns : NonSecureCycle s.regs) : StepInt.CycleEpilogueReady s := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact (cycleEpilogueReady_iff s).2 ⟨off.speIdle, fun _ => (cycleEndRouting_iff s).2
    ⟨ns.1, ns.2.1, ns.2.2, user.noAArch32Above, user.aa64el0,
      fun e => absurd (user.el0.symm.trans e) (by decide), off.mdscr.1⟩⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0EpilogueCard
