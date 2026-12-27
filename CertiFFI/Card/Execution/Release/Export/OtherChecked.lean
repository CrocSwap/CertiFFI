/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.ExclusiveCensus
public import CertiFFI.Card.Execution.Release.Export.ExclPairExit
public import CertiFFI.Card.Execution.Release.Export.WideCensus
public import CertiFFI.Card.Execution.Release.Export.StructureExact
public import CertiFFI.Card.Execution.Release.Export.StructureCase
public import CertiFFI.Card.Execution.Release.Export.HintCensus
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (CaseExit exactToCase knownForms memorySplit reducedMemory reducedSplit remaining_cases)
open IsaWitness.Release.Export.Memory.Lanes (residualOther)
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
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open IsaWitness.Release.Export.Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FaultOrderProfile

theorem otherCheckedExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (sys : d.form ∉ residualOther) (str : d.form ∉ formsStructureLoads) :
    CaseExit s w d.form (cs.prog real d.fields) x r := by
  by_cases known : d.form ∈ knownForms
  · exact knownExit start reach form known
  have H := l1CycleStart357S_toS3HypFullG start
  rcases remaining_cases (H.invCanon _ _ d.inInv) known with
    h | h | memory | atomic | excl | pair | branch
  · exact (sys h).elim
  · exact (str h).elim
  · rcases memorySplit memory with table | rest
    · exact exactToCase (memoryExit start reach form table)
    rcases reducedSplit _ rest with pac | cnt | rem
    · exact exactToCase (pacExit start reach form pac)
    · exact exactToCase (checkedPrewrite start reach form
        (List.mem_append_right _ (List.mem_singleton.mpr cnt)))
    simp only [reducedMemory, List.mem_append] at rem
    rcases rem with (lane | store) | wide
    · exact exactToCase (laneExact start reach form lane)
    · exact exactToCase (storesExact start reach form store)
    · exact exactToCase (wideExit start reach form wide)
  · exact exactToCase (atomicExit start reach form atomic)
  · exact exactToCase (exclusiveExit start reach form (List.mem_of_mem_drop excl))
  · exact exactToCase (exclPairExit start reach form pair)
  · exact exactToCase (branchExit start reach form branch)

theorem structureOtherExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (sys : d.form ∉ residualOther) :
    CaseExit s w d.form (cs.prog real d.fields) x r := by
  by_cases str : d.form ∈ formsStructureLoads
  · exact structureCase start reach form str
  exact otherCheckedExit start reach form sys str

end CertiFFI.Card.Execution.Release.Export.Faults
