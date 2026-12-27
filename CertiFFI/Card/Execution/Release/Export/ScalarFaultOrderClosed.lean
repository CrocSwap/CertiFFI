/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpLower
public import CertiFFI.Card.Execution.Release.Export.GuardActual
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3Undef

/-! # User Lane L2 (`#246` `ScalarFaultOrder`): sticky FPSR + trap under `ScalarFP.lower` -/

open IsaWitness.Release.Export.Access (FpEntry FpStop)
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Release.Export.UserAccess CertiFFI.Card.Execution.Release.Export.Access

namespace CertiFFI.Card.Execution.Release.Export.ScalarFaultOrderClosed
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : FpEntry := fpEntry

/-- **D1227 `ScalarFaultOrder` (Row 246)**: any `FpOnly` effect sequence lowered via
`ScalarFP.Effects.lower` into an `FpStop` continuation preserves sticky FPSR monotonicity and
produces `fpTrapExit ∧ ProjRegsFP` on trap, completely closed down to Sail. -/
theorem fpOnly_lower_closed {α : Type} {m : Effects α} (hm : FpOnly m)
    {k : α → Prog} (hk : ∀ a, FpStop (k a)) : FpStop (m.lower k) :=
  IsaWitness.Release.Export.Access.FpOnly.lower hm hk

end CertiFFI.Card.Execution.Release.Export.ScalarFaultOrderClosed
end
