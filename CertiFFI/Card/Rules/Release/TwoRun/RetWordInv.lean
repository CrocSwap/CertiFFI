/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetDecodeFlat
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodeNoErr
public import IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff

/-! Readiness and halt conditions supplied by the register return invariant. -/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std.UserView.SpeQuery (speReads)
set_option autoImplicit false

variable {I : State → Prop}

/-- `UserReady RET` at a record state with `SEE = -1`. -/
theorem RetStepInv.userReady (hI : RetStepInv I) {s : State} (h : I s)
    (hs : Register.SEE.get s.regs = -1) : UserReady Impl.Forms.Branch.RET.form s := by
  have u := (hI.ready s h).user
  exact ⟨u.el0, u.aarch64, u.aa64el0, hs ▸ (by decide), (fun k hk => nomatch hk),
    u.noAArch32Above, hI.impl s h, u.securityEncoding, hI.census s h⟩

theorem RetStepInv.halt [IsaWitness.ModelIface.Step.StepFacts] (hI : RetStepInv I) :
    ∀ s, I s → haltedAt s.regs = false :=
  fun s h => IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff.haltedAt_false_of_debugOff
    (hI.ready s h).off

end CertiFFI.Card.Rules.Release.TwoRun.RetWord
