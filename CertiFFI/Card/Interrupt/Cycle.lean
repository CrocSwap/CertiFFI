/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Effect
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.TwoRunMachineTop

/-! Split the actual Sail cycle once. Both exception paths and successful
commits must account for all bytes through the end of the cycle. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State)
open IsaWitness.Release.Export.TwoRunMachineTop
set_option autoImplicit false

def Handles (P : VA → Prop) (Config : LinuxK → State → Prop) (k : LinuxK) (p : RunStep)
    (stage : State → State → Prop) : Prop :=
  ∀ l s t, Config l s → (s = p.pre ∨ NoResidual.AtFetch s) → Start P k p l s → SailCycleV42 Rat s t →
    s.regs.PSTATE.EL = 0#2 → stage (resetSeeV42 s) t → Outcome P Config k p l s t

structure Stages (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) (p : RunStep) : Prop where
  debug : ∀ l s, Config l s → s.regs.PSTATE.EL = 0#2 → IsaWitness.Std.Debug.Off (resetSeeV42 s)
  /-- D2785: the actual EL0 fetch at the PC is off the GIC window. -/
  fetchOff : ∀ l s, Config l s → (s = p.pre ∨ NoResidual.AtFetch s) → Start P k p l s →
    s.regs.PSTATE.EL = 0#2 → FetchNoGIC.FetchOffGIC s
  pending : Handles P Config k p AsyncInterruptOutcome
  fetch : Handles P Config k p FetchStageFault
  fault : Handles P Config k p (DecodeExecFault Rat)
  normal : Handles P Config k p (NormalInstrCommit Rat)

variable {P : VA → Prop} {Config : LinuxK → State → Prop} {k l : LinuxK}
  {p : RunStep} {s t : State}

theorem Stages.form (h : Config k p.pre → Stages P Config k p) : Form P Config k p := by
  letI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
  intro pre l s cfg clean start el
  have h := h pre
  refine ⟨h.fetchOff l s cfg clean start el,fun t cy => ?_⟩
  rcases machineTop_four_way (real := Rat) (t := t) (h.debug l s cfg el) cy with a | b | c | d
  · exact h.pending l s t cfg clean start cy el a
  · exact h.fetch l s t cfg clean start cy el b
  · exact h.fault l s t cfg clean start cy el c
  · exact h.normal l s t cfg clean start cy el d

theorem Outcome.of_retry (away : t.regs.PSTATE.EL ≠ 0#2) (retry : Retry P k p l s t) :
    Outcome P Config k p l s t := by
  rw [Outcome, ite_eq_right away]
  exact .inr retry

theorem Outcome.of_commit (commit : Commit P k p l s t)
    (preserve : t.regs.PSTATE.EL = 0#2 → Config l t) : Outcome P Config k p l s t := by
  unfold Outcome
  split
  · exact ⟨commit, preserve ‹_›⟩
  · exact .inl commit

end CertiFFI.Card.Interrupt
end
