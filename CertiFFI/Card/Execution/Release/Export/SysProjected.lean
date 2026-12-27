/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.SysInstrProjection
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
public section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry IsaWitness.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

/-- Combine the terminal register handlers with the complete nonterminal dispatch. -/
theorem sysProjected {W : Footprint} {r : State} (gap : GapCtx fullInventory W r)
    (read : ∀ {u : State}, ExecInvP W r u → ∀ a b c d e t,
      ErrorCallQ u (.sys (.read a b c d e t)) →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((Call.sys (.read a b c d e t)).run u))
    (write : ∀ {u : State}, ExecInvP W r u → ∀ a b c d e t,
      ErrorCallQ u (.sys (.write a b c d e t)) →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((Call.sys (.write a b c d e t)).run u)) :
    ErrorCalls @ErrorCallQ W [.sys, .sysInstr128] r @PartTakenTerm := by
  intro α a u hk hi hq
  cases a with
  | sys op =>
    cases op with
    | accessCheck op0 op1 crn crm op2 rt dir =>
      exact ⟨fun _ => accessCheck_errorOK op0 op1 crn crm op2 rt dir hi,
        fun h => absurd h (by simp [PartTakenTerm])⟩
    | writePState field operand =>
      exact ⟨fun h => absurd trivial h, fun _ => writePState_errorOK field operand hi hq⟩
    | read a b c d e t =>
      exact ⟨fun h => absurd trivial h, fun _ => read hi a b c d e t hq⟩
    | write a b c d e t =>
      exact ⟨fun h => absurd trivial h, fun _ => write hi a b c d e t hq⟩
    | instr a b c d e t =>
      exact ⟨fun _ => instr_errorOK gap hi a b c d e t hq,
        fun h => absurd h (by simp [PartTakenTerm])⟩
    | instrR a b c d e t =>
      exact ⟨fun _ => instrR_errorOK hi (gcsDisabled gap) a b c d e t hq,
        fun h => absurd h (by simp [PartTakenTerm])⟩
    | read128 a b c d e t t2 =>
      exact ⟨fun _ => read128_errorOK hi a b c d e t t2 hq,
        fun h => absurd h (by simp [PartTakenTerm])⟩
    | write128 a b c d e t t2 =>
      exact ⟨fun _ => write128_errorOK hi a b c d e t t2 hq,
        fun h => absurd h (by simp [PartTakenTerm])⟩
    | instr128 a b c d e t t2 =>
      exact ⟨fun _ => instr128_errorOK hi a b c d e t t2 hq,
        fun h => absurd h (by simp [PartTakenTerm])⟩
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
