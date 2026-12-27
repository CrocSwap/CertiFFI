/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FullCensus
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.SingleCensus
public import CertiFFI.Card.Execution.Release.Export.PairCensus
public import CertiFFI.Card.Execution.Release.Export.SimdPairCensus
import IsaWitness.Cycle.Export.S3
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Faults (CaseExit exactToCase fullRetry knownForms memorySplit memoryTable remainingMemory)
open IsaWitness.Release.Export.Memory.Lanes (formsBranch formsExclPair residualOther)
open IsaWitness.Release.Export.Profile (formsAtomic formsExclusive)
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
open IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes IsaWitness.Cycle.Proof.User.Lanes
open IsaWitness.Release.Export.Profile

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem memoryExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ memoryTable) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  simp only [memoryTable, List.mem_append] at h
  rcases h with ((single | pair) | simd) | extra
  · exact singleExit start reach form single
  · exact pairExit start reach form pair
  · exact simdPairExit start reach form simd
  · exact extraExit start reach form extra

theorem fullCycle (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    ((EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∨
      ∃ f x dr w r, ∃ (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
        ReachExec s f x dr w ∧ ExecForm real fullInventory w x r d cs ∧
        d.form ∉ knownForms ∧ d.form ∉ memoryTable ∧
        (d.form ∈ residualOther ∨ d.form ∈ formsStructureLoads ∨ d.form ∈ remainingMemory ∨
          d.form ∈ formsAtomic ∨ d.form ∈ formsExclusive.drop 6 ∨ d.form ∈ formsExclPair ∨
          d.form ∈ formsBranch) ∧ ¬ CaseExit s w d.form (cs.prog real d.fields) x r) ∧
      EntryHostPC s t := by
  obtain ⟨result, host⟩ := cycleCensus start cfg (fullRetry s c acc) hc nz
  refine ⟨result.imp_right ?_, host⟩
  rintro ⟨a, b, draw, word, v, dec, branch, reach, form, outside, rest, bad⟩
  have noMem := fun h => bad (exactToCase (memoryExit start reach form h))
  refine ⟨a, b, draw, word, v, dec, branch, reach, form, outside, noMem, ?_, bad⟩
  exact rest.imp_right fun h => h.imp_right fun k =>
    k.imp_left fun m => (memorySplit m).resolve_left noMem

end CertiFFI.Card.Execution.Release.Export.Faults
