/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.SystemStatic
public import CertiFFI.Card.Execution.Release.Export.MemoryCensus
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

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
open CertiFFI.Card.Execution.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open CertiFFI.Card.Execution.Release.Export.Profile

def knownForms : List Form := staticForms ++ vectorForms ++ orderedExclusive ++ systemStatic

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem exactToCase {p : Prog} {op : Form} (h : Syndrome.ExactFormExit p x r) :
    CaseExit s w op p x r := by
  intro u
  refine ⟨(h u).1, fun run hel => ?_⟩
  obtain ⟨ready, eq⟩ := (h u).2 run hel
  exact ⟨ready, .inl eq⟩

theorem systemStaticExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemStatic) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have args := scope357 (real := real) start f x r dr w d cs reach form
  exact exit_of_faultCase H directEntry reach form args (.inr
    (checkedSystemStatic.faultCase H reach form h (CertiFFI.Card.Execution.Release.Export.Primitive.simpleCalls _ _)))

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

def Remaining (op : Form) : Prop :=
  op ∈ residualOther ∨ op ∈ formsStructureLoads ∨ op ∈ formsCensusFamilies ∨
  op ∈ formsAtomic ∨ op ∈ formsExclusive.drop 6 ∨ op ∈ formsExclPair ∨ op ∈ formsBranch

theorem remaining_cases {op : Form} {wit : FormWitness op}
    (canon : fullInventory op = some wit) (outside : op ∉ knownForms) : Remaining op := by
  by_cases sys : op ∈ residualOther
  · exact .inl sys
  by_cases st : op ∈ formsStructureLoads
  · exact .inr (.inl st)
  have h := other_forms canon sys st
  simp only [knownForms, staticForms, vectorForms, orderedExclusive,
    List.mem_append, not_or] at outside
  simp only [formsProfileFamilies, List.mem_append] at h
  have part : op ∈ formsExclusive → op ∈ formsExclusive.drop 6 := by
    intro mem
    have m := List.mem_append.mp (show op ∈ formsExclusive.take 6 ++ formsExclusive.drop 6 by
      rw [List.take_append_drop]; exact mem)
    exact m.resolve_left outside.1.2.2
  unfold Remaining
  grind only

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
