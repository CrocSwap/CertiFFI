/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardProgressDefs
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Cycle.Export.ProgramRunUser
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleDecode
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleDraws
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleEnd
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleFrame
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleMid
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CyclePending
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleReset
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.ProfileOff
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePrologue
/-!
# IsaWitness.Release.Export.CardProgress

D2 (progress) statement for a card: at each card pc, under the card's Ready/Site predicate and no
pending interrupt, a user cycle exists. `ProgressQuiet` is the card's `StepProgG` with
`Q := fun s => QuietPend s.regs`.

The cycle's interrupt request does not decide anything: `cycleDraws` forces its six take flags
true. `TakePendingInterrupts` decides from the state, and `QuietPend` is the condition there: no
physical GIC interrupt pending (`__GIC_Pending = none`; the model's physical FIQ and SError lines
are constant `false`), and no virtual interrupt routed to EL0's regime (`HCR_EL2.TGE = 1`, or
`AMO = IMO = FMO = 0`). The model has no FIQ or SError sources (`FIQPending` and
`IsPhysicalSErrorPending` are `false`). Real FIQ and SError arrivals on the chip are the ¬Quiet
branch of the environment (J5'/J6, and Doug's firmware item).

`QuietPend` at the card's start and `QuietPendKept` are named OPEN environment hypotheses (boss,
D2): an interrupt can become pending between cycles. The other branch (an interrupt is pending and
the cycle takes an IRQ/FIQ/SError entry above EL0) belongs to the join (M1b'), as a kernel event
after which the thread terminates, blocks, or resumes with the view kept. That coverage is pending
sve-v's J5'/J6 and reviewer-2's confirmation. The EL3-routed (firmware) case is on Doug's list.

Superseded (SUPERSEDED-D1746): the earlier `QuietReq`, `ProgressAt`, `QuietKept`, and
`quiet_takePending` stated the condition on the request's take flags, which is unsatisfiable.

Non-vacuity: `quietPend_w11` (W11's start is quiet) and `takePending_w11` (D2b applied at W11 with
the real cycle request).
-/

@[expose] public section
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.ChipPremises
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend takePending_quiet)

/-- `ProgressQuiet` is the card's `StepProgG` with `Q := fun s => QuietPend s.regs`. -/
theorem progressQuiet_eq (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (R : BitVec 64 → State → Prop) (inRegion : BitVec 64 → Prop) :
    ProgressQuiet real inv R inRegion =
      StepProgG (UserCycle real inv) R inRegion (fun s => QuietPend s.regs) := rfl

/-- **D2b at the cycle.** At a quiet EL0 AArch64 user state, the cycle's own request (all take flags
true) gets `false` from `TakePendingInterrupts`, keeping registers, memory, tags and events. -/
theorem quiet_cycleTakePending {s : State} (user : Debug.UserCtx s)
    (noNmi : featureAt s.regs .FEAT_NMI = false) (hq : QuietPend s.regs) :
    ∃ req s1, cycleDraws s = .ok req s ∧ TakePendingInterrupts req s = .ok false s1 ∧
      Exception.Drive.Same s s1 := by
  obtain ⟨s1, h, same⟩ := takePending_quiet s _ user noNmi hq
  exact ⟨_, s1, IsaWitness.ModelIface.Step.TwoRun.cycleDraws_run s, h, same⟩

/-- `FEAT_NMI = false` for D2b comes from the cycle's interrupt-entry configuration (`intCfg` of
`S3HypFullG`). -/
theorem noNmi_of_intCfg {r : Regs} (h : CycleInterruptEntryConfig r) :
    featureAt r .FEAT_NMI = false :=
  h.2.1

end CertiFFI.Card.Rules.Release.Export.CardProgress
end
