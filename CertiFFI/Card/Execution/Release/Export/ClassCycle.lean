/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ClassCycleDefs
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.OtherActual
public import CertiFFI.Card.Execution.Release.Export.StaticCycle
public import CertiFFI.Card.Execution.Release.Export.ActualHostPC
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5CP4
import CertiFFI.Card.Execution.Release.Export.WordScope357
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (CaseCensus CaseExit directEntry exit_of_faultCase staticChecked staticForms)
@[expose] public noncomputable section
open IsaWitness.Release
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

omit [SailReal.Laws real] in
theorem scope357 (start : L1CycleStartPremises357S fullInventory inv s c acc) :
    S3RunScope real @LandScopeQ357S inv s := by
  have H := l1CycleStart357S_toS3HypFullG start
  apply CertiFFI.Card.Execution.Memory.Translation.Scope357.runScope_of_word357S real inv s H.invCanon
  rintro f x dr w ⟨b, reach, fetch, mid⟩
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  obtain ⟨alts, _⟩ := facts.s3_partFetch inv s c acc H b dr reach
  rcases alts with ⟨alt, mem, pa, a, g, p, f', _, ok, eq, _⟩ | ⟨_, _, _, eq, _⟩
  · rw [eq] at fetch
    cases fetch
    exact start.word.word357 alt mem pa a g p ok
  · rw [eq] at fetch
    contradiction

theorem classCycle (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (casesAt : CaseCensus real inv s) :
    (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t := by
  have scope : S3RunScope real @LandScopeQ357S inv s := scope357 start
  have ctl := IsaWitness.Export.C2.cfgAtControlLocal
  have fetch := IsaWitness.Export.S4.s4_fetchInstr
  refine ⟨?_, CertiFFI.Card.Execution.Release.Export.Host.entryHostPC_actual ctl fetch start cfg scope hc⟩
  have exactEnd (eq : projRegs t = projRegs s) : EntryOffsetFP s t ∨ StructureEntry real inv s t :=
    .inl (.inl ⟨0, .inl rfl, by simp [eq], by intro h; contradiction⟩)
  rcases cycleCases ctl fetch start cfg wr scope hc nz with eq |
    ⟨f, x, dr, w, r, d, cs, u, reach, form, args, pre, err⟩
  · exact exactEnd eq
  have localExit := casesAt f x dr w r d cs reach form args u
  rcases err with ⟨e, run, kind, hw, eq⟩ | ⟨run, hel, finish⟩
  · exact exactEnd (eq.trans ((localExit.1 e run kind hw).trans pre))
  obtain ⟨ready, outcome⟩ := localExit.2 run hel
  obtain ⟨post, _, _, esr⟩ := entryEnd_regs finish ready hel
  rcases outcome with eq | ⟨svc, ec, eq⟩ | ⟨other, trap, flags⟩ | ⟨other, mem, ec, lane⟩
  · exact exactEnd (post.trans (eq.trans pre))
  · exact .inl (.inl ⟨4, .inr rfl, by rw [post]; exact eq.trans pre,
      fun _ => ⟨by rw [esr, ec], svc⟩⟩)
  · exact .inl (.inr ⟨other, by unfold fpTrapExit; rw [esr]; exact trap,
      by rw [post, ← pre]; exact flags⟩)
  · exact .inr ⟨other, by rw [esr, ec], f, x, dr, w, r, u, d, cs, reach, form, mem,
      run, hel, finish, post, by rw [← pre]; exact lane⟩

theorem checkedPrewrite (start : L1CycleStartPremises357S fullInventory inv s c acc)
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32} {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields} (reach : ReachExec s f x dr w)
    (form : ExecForm real inv w x r d cs) (mem : d.form ∈ staticForms) :
    Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have args := scope357 (real := real) start f x r dr w d cs reach form
  exact exit_of_faultCase H directEntry reach form args (.inr
    (staticChecked.faultCase H reach form mem (IsaWitness.Release.Export.Primitive.simpleCalls _ _)))

theorem classCycle_remaining (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (rest : ∀ f x dr w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s f x dr w → ExecForm real inv w x r d cs →
      (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
      d.form ∉ staticForms → CaseExit s w d.form (cs.prog real d.fields) x r) :
    (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t := by
  apply classCycle start cfg wr hc nz
  intro f x dr w r d cs reach form args
  by_cases h : d.form ∈ staticForms
  · intro u
    have ex := checkedPrewrite start reach form h u
    refine ⟨ex.1, fun run hel => ?_⟩
    obtain ⟨ready, eq⟩ := ex.2 run hel
    exact ⟨ready, .inl eq⟩
  exact rest f x dr w r d cs reach form args h

end CertiFFI.Card.Execution.Release.Export.Faults
