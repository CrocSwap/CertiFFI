/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.Export.LaneFault
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.StructureReached
public import CertiFFI.Card.Execution.Release.Export.SimdStructL5AP4
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Memory.Lanes (PriorRead)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes OSWitness.Deploy.Execution.Proof.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts


open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved
open IsaWitness.Forms.Impl.Forms

theorem changedEntry (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t) {j : Fin 32}
    (change : (projRegs t).vlow j ≠ (projRegs s).vlow j) :
    ∃ word, cycleA64Word s = some word ∧
      ∃ prior i rest, structureTargets word = prior ++ i :: rest ∧
        j ∈ prior ∧ prior ≠ [] ∧ 2 ≤ (structureTargets word).length ∧
        PriorRead (projRegs s) ∧
        ∃ (v z : State) (va : BitVec 64) (n : Nat) (a : AccessDescriptor),
          Mem_read va n a v = .error (.User (.Error_ExceptionTaken ())) z ∧
          SyncEnd z t ∧ projRegs t = projRegs v ∧ (projRegs v).vlow j ≠ (projRegs s).vlow j := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,ok⟩
  · exact (change (by rw [eq])).elim
  obtain ⟨_,_,_,_,_,word,_,z,_,_,seen,_,_,_,_,sync,same,fault⟩ := entry
  rw [same] at change
  obtain ⟨pre,i,rest,targets,mem,ne,len,v,va,n,a,bad,kept,diff⟩ :=
    IsaWitness.Release.Export.LaneFault.changedBeforeFault fault change
  exact ⟨word,observedWord start _ _ _ _ seen,pre,i,rest,targets,mem,ne,len,ok,
    v,z,va,n,a,bad,sync,same.trans kept,diff⟩

theorem changedNotProtected (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (change : (projRegs t).vlow 0 ≠ (projRegs s).vlow 0) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧ ¬ EntryOffsetFP s t := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact (change (by rw [eq])).elim
  exact ⟨entry.2.1, fun exactExit => change (noLaneChange24 exactExit entry.2.1)⟩

theorem reachedLd1LanePost (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (y : SimdStructure.Ld1LanePost.Fields) (obs : cycleA64Word s = some
      (SimdStructure.Ld1LanePost.encode y)) :
    projRegs t = projRegs s := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact eq
  · obtain ⟨_,_,_,_,_,_,_,v,_,_,seen,_,_,_,_,_,same,fault⟩ := entry
    have word := Option.some.inj ((observedWord start _ _ _ _ seen).symm.trans obs)
    rw [word] at fault
    rw [same]
    exact IsaWitness.Release.Export.LaneFault.ld1LanePost y fault

theorem reachedLd2Lane (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (y : SimdStructure.Ld2Lane.Fields) (obs : cycleA64Word s = some (SimdStructure.Ld2Lane.encode
      y)) :
    LaneAgree [targetReg y.rt] (projRegs s) (projRegs t) := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact LaneAgree.of_eq eq
  · obtain ⟨_,_,_,_,_,_,_,v,_,_,seen,_,_,_,_,_,same,fault⟩ := entry
    have word := Option.some.inj ((observedWord start _ _ _ _ seen).symm.trans obs)
    rw [word] at fault
    rw [same]
    exact IsaWitness.Release.Export.LaneFault.ld2Lane y fault

theorem reachedLd3Lane (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (y : SimdStructure.Ld3Lane.Fields) (obs : cycleA64Word s = some (SimdStructure.Ld3Lane.encode
      y)) :
    LaneAgree [targetReg y.rt, nextVectorReg (targetReg y.rt)] (projRegs s) (projRegs t) := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact LaneAgree.of_eq eq
  · obtain ⟨_,_,_,_,_,_,_,v,_,_,seen,_,_,_,_,_,same,fault⟩ := entry
    have word := Option.some.inj ((observedWord start _ _ _ _ seen).symm.trans obs)
    rw [word] at fault
    rw [same]
    exact IsaWitness.Release.Export.LaneFault.ld3Lane y fault

theorem reachedLd4Lane (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (y : SimdStructure.Ld4Lane.Fields) (obs : cycleA64Word s = some (SimdStructure.Ld4Lane.encode
      y)) :
    LaneAgree [targetReg y.rt, nextVectorReg (targetReg y.rt),
      nextVectorReg (nextVectorReg (targetReg y.rt))] (projRegs s) (projRegs t) := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact LaneAgree.of_eq eq
  · obtain ⟨_,_,_,_,_,_,_,v,_,_,seen,_,_,_,_,_,same,fault⟩ := entry
    have word := Option.some.inj ((observedWord start _ _ _ _ seen).symm.trans obs)
    rw [word] at fault
    rw [same]
    exact IsaWitness.Release.Export.LaneFault.ld4Lane y fault

end CertiFFI.Card.Execution.Memory.Lanes
