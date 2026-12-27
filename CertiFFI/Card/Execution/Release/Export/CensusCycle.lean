/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.VectorCycle
public import IsaWitness.Release.Export.CensusCycle
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.SystemStatic
public import IsaWitness.Release.Export.MemoryCensus
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (CaseExit Remaining directEntry exactToCase exit_of_faultCase knownForms orderedExit remaining_cases)
open IsaWitness.Release.Export.SystemCases (checkedSystemStatic systemStatic)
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
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes
open IsaWitness.Release.Export.Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem systemStaticExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemStatic) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have args := scope357 (real := real) start f x r dr w d cs reach form
  exact exit_of_faultCase H directEntry reach form args (.inr
    (checkedSystemStatic.faultCase H reach form h (IsaWitness.Release.Export.Primitive.simpleCalls _ _)))

theorem knownExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ knownForms) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  simp only [knownForms, List.mem_append] at h
  rcases h with ((st | vec) | ord) | sys
  · exact exactToCase (checkedPrewrite start reach form st)
  · exact vectorCase start reach form vec
  · exact exactToCase (orderedExit (l1CycleStart357S_toS3HypFullG start) reach form
      (scope357 (real := real) start f x r dr w d cs reach form) ord)
  · exact exactToCase (systemStaticExit start reach form sys)

theorem cycleCensus (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    ((EntryOffsetFP s t ∨ StructureEntry real inv s t) ∨
      ∃ f x dr w r, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
        ReachExec s f x dr w ∧ ExecForm real inv w x r d cs ∧
        d.form ∉ knownForms ∧ Remaining d.form ∧
        ¬ CaseExit s w d.form (cs.prog real d.fields) x r) ∧ EntryHostPC s t := by
  have scope : S3RunScope real @LandScopeQ357S inv s := scope357 start
  refine ⟨?_, CertiFFI.Card.Execution.Release.Export.Host.entryHostPC_actual IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr start cfg scope hc⟩
  apply Classical.byContradiction
  intro bad
  apply bad
  left
  refine (classCycle start cfg wr hc nz ?_).1
  intro a b draw word v dec branch reach form _
  by_cases mem : dec.form ∈ knownForms
  · exact knownExit start reach form mem
  apply Classical.byContradiction
  intro failed
  have H := l1CycleStart357S_toS3HypFullG start
  exact bad (.inr ⟨a, b, draw, word, v, dec, branch, reach, form, mem,
    remaining_cases (H.invCanon _ _ dec.inInv) mem, failed⟩)

end CertiFFI.Card.Execution.Release.Export.Faults
