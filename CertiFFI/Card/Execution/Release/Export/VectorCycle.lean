/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.ClassCycle
public import CertiFFI.Card.Execution.Release.Export.AccessActual
public import CertiFFI.Card.Execution.Release.Export.CheckedSaturating0
public import CertiFFI.Card.Execution.Release.Export.CheckedSaturating1
public import CertiFFI.Card.Execution.Release.Export.CheckedSaturating2
public import CertiFFI.Card.Execution.Release.Export.CheckedSaturating3
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Access (CheckedAccess)
@[expose] public noncomputable section
open IsaWitness.Release
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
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

open CertiFFI.Card.Execution.Memory.Lanes IsaWitness.Release.Export.UserAccess CertiFFI.Card.Execution.Release.Export.Access

def vectorForms : List Form :=
  formsFpFamilies ++ formsSaturating0 ++ formsSaturating1 ++ formsSaturating2 ++ formsSaturating3

theorem checkedVector : CheckedAccess vectorForms :=
  (((checkedFpFamilies_actual.append (checkedSaturating0 trapProjection)).append
    (checkedSaturating1 trapProjection)).append (checkedSaturating2 trapProjection)).append
      (checkedSaturating3 trapProjection)

theorem vector_nonSvc : Form.svc_aarch64_instrs_system_exceptions_runtime_svc ∉ vectorForms := by
  decide +kernel

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

omit [SailReal.Laws real] in
theorem nonSvc (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (ne : d.form ≠ Form.svc_aarch64_instrs_system_exceptions_runtime_svc) :
    Boundary.cycleSvcWord s = none := by
  apply Classical.byContradiction
  intro hw
  have svc := svcWord_of_reachExec start.runState.aarch64 start.runState.hnoReset hw reach
  apply ne
  rcases form.2.2 with ⟨hd, _⟩ | ⟨_, _, _, _, _, _, _, _, hd, _⟩
  · exact Option.some.inj ((classify_form hd).symm.trans (classifyForm_svc svc))
  · exact classifyFormAbove_svc svc (classifyAbove_form hd)

theorem vectorExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ vectorForms) : Syndrome.FormExitFP (cs.prog real d.fields) x r :=
  checkedVector.at_case (l1CycleStart357S_toS3HypFullG start) reach form
    (scope357 (real := real) start f x r dr w d cs reach form) h

theorem vectorCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ vectorForms) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  intro u
  have reg := vectorExit start reach form h u
  refine ⟨reg.1, fun run hel => ?_⟩
  obtain ⟨ready, eq | fp⟩ := reg.2 run hel
  · exact ⟨ready, .inl eq⟩
  have hw := nonSvc start reach form (fun e => vector_nonSvc (e ▸ h))
  exact ⟨ready, .inr (.inr (.inl ⟨hw, fp⟩))⟩

/-- The residual identifies an executed form outside the static and FP tables, including
on a SEE retry. In particular the first classification is not used as a proxy. -/
def OutsideFP (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∃ f x dr w r, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s f x dr w ∧ ExecForm real inv w x r d cs ∧
    d.form ∉ staticForms ∧ d.form ∉ vectorForms

theorem checkedCycleFP (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    EntryOffsetFP s t ∨ OutsideFP real inv s := by
  have exactEnd (eq : projRegs t = projRegs s) : EntryOffsetFP s t :=
    .inl ⟨0, .inl rfl, by simp [eq], by intro h; contradiction⟩
  rcases cycleCases IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      start cfg wr (scope357 start) hc nz with eq |
    ⟨a, b, draw, word, v, dec, branch, u, reach, form, args, pre, err⟩
  · exact .inl (exactEnd eq)
  have dispatch :
      (Syndrome.ExactFormExit (branch.prog real dec.fields) b v ∨
      (Boundary.cycleSvcWord s = none ∧ Syndrome.FormExitFP (branch.prog real dec.fields) b v)) ∨
      OutsideFP real inv s := by
    by_cases st : dec.form ∈ staticForms
    · exact .inl (.inl (checkedPrewrite start reach form st))
    by_cases vec : dec.form ∈ vectorForms
    · exact .inl (.inr ⟨nonSvc start reach form (fun h => vector_nonSvc (h ▸ vec)),
        vectorExit start reach form vec⟩)
    exact .inr ⟨a, b, draw, word, v, dec, branch, reach, form, st, vec⟩
  rcases dispatch with known | outside
  · left
    rcases err with ⟨e, run, kind, hw, eq⟩ | ⟨run, hel, finish⟩
    · apply exactEnd
      rcases known with ex | ⟨_, ex⟩ <;>
        exact eq.trans (((ex u).1 e run kind hw).trans pre)
    rcases known with ex | ⟨noSvc, ex⟩
    · obtain ⟨ready, eq⟩ := (ex u).2 run hel
      exact exactEnd ((entryEnd_regs finish ready hel).1.trans (eq.trans pre))
    obtain ⟨ready, outcome⟩ := (ex u).2 run hel
    obtain ⟨post, _, _, esr⟩ := entryEnd_regs finish ready hel
    rcases outcome with eq | ⟨trap, flags⟩
    · exact exactEnd (post.trans (eq.trans pre))
    exact .inr ⟨noSvc, by unfold fpTrapExit; rw [esr]; exact trap,
      by rw [post, ← pre]; exact flags⟩
  exact .inr outside

theorem entryOffsetFP_checked (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (covered : ∀ f W, inv f = some W → f ∈ staticForms ∨ f ∈ vectorForms) :
    EntryOffsetFP s t := by
  apply (checkedCycleFP start cfg wr hc nz).resolve_right
  rintro ⟨_, _, _, _, _, dec, _, _, _, st, vec⟩
  exact vec ((covered _ _ dec.inInv).resolve_left st)

end CertiFFI.Card.Execution.Release.Export.Faults
