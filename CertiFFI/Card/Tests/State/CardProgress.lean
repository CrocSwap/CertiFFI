/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardProgress
public import CertiFFI.Card.Tests.State.W11.Debug

open IsaWitness.Release.Export.CardProgress (quiet_cycleTakePending)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend takePending_quiet)



open CertiFFI.Card.Tests.State.W11 in
/-- Non-vacuity: W11's start is quiet. -/
theorem quietPend_w11 : QuietPend st.regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> decide +kernel

open CertiFFI.Card.Tests.State.W11 in
/-- Non-vacuity of D2b: at W11's start, the real cycle request gets `false`. -/
theorem takePending_w11 :
    ∃ req s1, cycleDraws st = .ok req st ∧ TakePendingInterrupts req st = .ok false s1 :=
  have user : Debug.UserCtx st :=
    ⟨rfl, rfl, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩
  have noNmi : featureAt st.regs .FEAT_NMI = false := by decide +kernel
  have ⟨req, s1, hd, ht, _⟩ := quiet_cycleTakePending user noNmi quietPend_w11
  ⟨req, s1, hd, ht⟩

end CertiFFI.Card.Rules.Release.Export.CardProgress
