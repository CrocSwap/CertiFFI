/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.G4TpiWitnessDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.QuietPoll
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.TpiChoiceOff
@[expose] public noncomputable section
/-!
# IsaWitness.Release.Export.G4TpiWitness

D2049 witness (CT0 T6(3) G4, TPI) for `TpiChoiceOff.takePending_false_choice_agreeOff`. The two
states are `stK true` and `stK true` with `PSTATE.I` flipped (`stI`). They agree on
`pollPubReads ∪ {EL, nRW}`, differ in the mask, and have equal choice inputs. Both
`TakePendingInterrupts` runs (every source requested) are real and return `.ok false`
(`QuietPoll.takePending_quiet`).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.UserView.PollPub
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK regs_stK)

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.G4TpiWitness
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export

attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts

/-- The witness states differ in `PSTATE.I`. -/
theorem stI_mask_ne : stI.regs.PSTATE.I ≠ (stK true).regs.PSTATE.I := by
  show ~~~regsK.PSTATE.I ≠ regsK.PSTATE.I
  generalize regsK.PSTATE.I = x
  revert x; decide

private theorem tpiV_disjI : (tpiV.all fun l => !LocAlg.overlap l (Loc.pstate .I)) = true := by
  decide

theorem agree_I : Agree tpiV (stK true).regs stI.regs := by
  intro l hl
  have hd : LocAlg.overlap l (Loc.pstate .I) = false := by
    have := List.all_eq_true.mp tpiV_disjI l hl
    simpa using this
  show l.copy regsK ((Loc.pstate .I).copy _ regsK) = (Loc.pstate .I).copy _ regsK
  rw [LocAlg.copy_comm l (Loc.pstate .I) hd, LocAlg.copy_self]

theorem user_I : Debug.UserCtx stI :=
  let u := LtbCt0Witness.user true
  ⟨u.el0, u.aarch64, u.noAArch32Above, u.securityEncoding, u.aa64el0, u.pmuCounters⟩

/-- `takePending_false_choice_agreeOff`'s hypotheses hold together on `stK true` and `stI`, with
real `.ok false` runs. -/
theorem takePending_false_choice_agreeOff_witness : IsaWitness.ModelIface.Step.StepFacts ∧
    ∃ (req : InterruptReq) (V : List Loc) (s₁ s₂ t₁ t₂ : State),
    (∀ l ∈ pollPubReads, l ∈ V) ∧ Loc.pstate .EL ∈ V ∧ Loc.pstate .nRW ∈ V ∧
    Debug.UserCtx s₁ ∧ Debug.UserCtx s₂ ∧ Agree V s₁.regs s₂.regs ∧
    s₁.choiceState = s₂.choiceState ∧ s₁.choiceOcc = s₂.choiceOcc ∧
    TakePendingInterrupts req s₁ = .ok false t₁ ∧
    TakePendingInterrupts req s₂ = .ok false t₂ := by
  obtain ⟨t₁, h₁, -⟩ :=
    IsaWitness.ModelIface.Arch.Export.QuietPoll.takePending_quiet (stK true)
    reqAll (LtbCt0Witness.user true) LtbCt0Witness.noNmi LtbCt0Witness.quiet
  obtain ⟨t₂, h₂, -⟩ := IsaWitness.ModelIface.Arch.Export.QuietPoll.takePending_quiet stI
    reqAll user_I LtbCt0Witness.noNmi LtbCt0Witness.quiet
  exact ⟨inferInstance, reqAll, tpiV, stK true, stI, t₁, t₂,
    fun l hl => List.mem_append_left _ hl, by decide, by decide,
    LtbCt0Witness.user true, user_I, agree_I, rfl, rfl, h₁, h₂⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.G4TpiWitness
end
