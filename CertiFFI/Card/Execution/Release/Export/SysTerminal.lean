/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.DispatchAtCall
public import CertiFFI.Card.Execution.Release.Export.TrapAllProjected

open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
public section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysRegDispatch
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false

/-- Use the existing chip/OS scope to instantiate a register dispatcher at the
call state. Non-taken errors preserve the caller's projection by transitivity. -/
theorem terminalDispatch {W : Footprint} {r u : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r) (hi : ExecInvP W r u)
    (m : SailM Unit)
    (dispatch : TrapAllOK [] u (TakenRegs r) → DispatchInvs [] u →
      ∀ v, ExecInvW [] u v →
        StepOK (ExecW u) (fun t => ([] : Footprint) = [] → projRegs t = projRegs u)
          (TakenRegs r) (m v)) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) (m u) := by
  apply projectedTerminal (m := m) hi
  intro hu
  have step := dispatch (trapAllProjected hi) (dispatchAtCall gap cfg hi) u hu
  generalize m u = result at step ⊢
  cases result with
  | ok => exact step
  | error err t =>
    cases err with
    | User e =>
      refine ⟨step.1, ?_⟩
      have post := step.2
      split at post <;> split
      · exact post
      · contradiction
      · contradiction
      · exact (post rfl).trans (projRegs_of_execInvP hi)
    | _ => exact step

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
