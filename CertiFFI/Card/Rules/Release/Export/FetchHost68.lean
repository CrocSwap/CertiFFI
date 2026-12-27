/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Walk.Regime
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.FetchFrame68

open IsaWitness.Release.Export.Assumptions (RunPremises)
public section
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.RunPremises
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Std.Leak.WalkRegime
namespace CertiFFI.Card.Rules.Release.Export.Fetch68
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- A profile checking the actual host bit at cycle start suffices for
any later fetch using the same translation configuration. -/
theorem host {s q : State} {c : Cfg} {a b : AccessDescriptor}
    (start : RunPremises s c a) (cut : RunPremises q c b)
    (mode : (Regime.elIsInHost0 { (default : State) with regs := s.regs }).1 = true) :
    runVal (TranslationRegime EL0) q = some .Regime_EL20 := by
  have scope : InScope s s.regs._PC a c := by cases start.tr <;> assumption
  have later : InScope q q.regs._PC b c := by cases cut.tr <;> assumption
  obtain ⟨_,first⟩ := Translate.Proof.cfgAt_facts scope.cfg
  obtain ⟨_,last⟩ := Translate.Proof.cfgAt_facts later.cfg
  have off := first.rme
  unfold HaveRME runVal at off
  rw [IsaWitness.Std.feature_run] at off
  have reg := first.regime
  rw [runVal_regime s (Option.some.inj off)] at reg
  rw [host0_fst] at mode
  change host0R s.regs = true at mode
  unfold regimeV at reg
  rw [mode] at reg
  rw [last.regime]
  cases h : secV s.regs.PSTATE.EL s.regs <;> rw [h] at reg
  · contradiction
  simp only [Option.map_some,Option.some.injEq,ite_true] at reg
  rw [← reg]
  split
  · have allowed := first.v1
    rw [← reg] at allowed
    split at allowed <;> first | contradiction | (cases allowed)
  · rfl

#print axioms host
end CertiFFI.Card.Rules.Release.Export.Fetch68
