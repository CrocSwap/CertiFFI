/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.StructureCase
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Memory.Lanes (PriorRead ReadPath)
open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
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

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts


open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem reachedFault (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2)
    (changed : projRegs u ≠ projRegs r) :
    LaneFault (structureTargets w) (projRegs r) u ∧
    ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24 ∧ PriorRead (projRegs r) := by
  rcases structureRun start reach form h run with reg | ⟨_, fault, ec, prev⟩
  · have pre : TakenRegs r u := reg
    exact (changed (pre nz).2).elim
  exact ⟨fault,ec,prev rfl changed⟩

theorem reachedSchedule (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) :
    projRegs u = projRegs r ∨
      ∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
        LaneAgree prior (projRegs r) (projRegs u) ∧
        ∃ (v : State) (va : BitVec 64) (n : Nat) (a : AccessDescriptor),
          Mem_read va n a v = .error (.User (.Error_ExceptionTaken ())) u ∧
          projRegs u = projRegs v := by
  by_cases eq : projRegs u = projRegs r
  · exact .inl eq
  obtain ⟨pre,i,rest,word,agree,_,bad⟩ := (reachedFault start reach form h run nz eq).1
  exact .inr ⟨pre,i,rest,word,agree,bad⟩

theorem reachedBounds (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) :
    let rt := targetReg (w.extractLsb' 0 5)
    if w.getLsbD 24 then
      LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2] (projRegs r) (projRegs u)
    else
      LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
        (projRegs r) (projRegs u) := by
  by_cases eq : projRegs u = projRegs r
  · intro rt; split <;> exact LaneAgree.of_eq eq
  exact (reachedFault start reach form h run nz eq).1.wordBound

theorem reachedSingle (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (single : w.getLsbD 24 = true) :
    let rt := targetReg (w.extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2] (projRegs r) (projRegs u) := by
  simpa only [single, ↓reduceIte] using reachedBounds start reach form h run nz

theorem reachedMultiple (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (multi : w.getLsbD 24 = false) :
    let rt := targetReg (w.extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs r) (projRegs u) := by
  simpa only [multi, Bool.false_eq_true, ↓reduceIte] using reachedBounds start reach form h run nz

theorem reachedChange (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) {j : Fin 32}
    (changed : (projRegs u).vlow j ≠ (projRegs r).vlow j) :
    ∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
      j ∈ prior ∧ prior ≠ [] ∧ 2 ≤ (structureTargets w).length ∧
      PriorRead (projRegs r) ∧
      ∃ (v : State) (va : BitVec 64) (n : Nat) (a : AccessDescriptor),
        Mem_read va n a v = .error (.User (.Error_ExceptionTaken ())) u ∧
        projRegs u = projRegs v ∧ (projRegs v).vlow j ≠ (projRegs r).vlow j := by
  have ne : projRegs u ≠ projRegs r := fun e => changed (by rw [e])
  obtain ⟨⟨prior,i,rest,eq,agree,_,v,va,n,a,bad,kept⟩,_,prev⟩ :=
    reachedFault start reach form h run nz ne
  have mem := agree.changed_mem changed
  refine ⟨prior,i,rest,eq,mem,List.ne_nil_of_mem mem,?_,prev,v,va,n,a,bad,kept,?_⟩
  · have pos := List.length_pos_of_mem mem
    rw [eq, List.length_append, List.length_cons]
    omega
  · rw [← kept]; exact changed

/-- The path starts at the actual decoded case, follows the chosen branches and each
writeback, and ends in the same abort. Only ReadPath.read can set the flag to true. -/
theorem orderedChange (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) {j : Fin 32}
    (changed : (projRegs u).vlow j ≠ (projRegs r).vlow j) :
    ReadPath u (cs.prog real d.fields) r true ∧
    ∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
      j ∈ prior ∧ prior ≠ [] ∧ 2 ≤ (structureTargets w).length ∧
      ∃ (v : State) (va : BitVec 64) (n : Nat) (a : AccessDescriptor),
        Mem_read va n a v = .error (.User (.Error_ExceptionTaken ())) u ∧
        projRegs u = projRegs v ∧ (projRegs v).vlow j ≠ (projRegs r).vlow j := by
  have ne : projRegs u ≠ projRegs r := fun eq => changed (by rw [eq])
  rcases structureTrace start reach form h run with reg | ⟨_,b,path,pos⟩
  · exact (ne (((show TakenRegs r u from reg) nz).2)).elim
  obtain ⟨pre,i,rest,eq,mem,nonempty,len,_,bad⟩ :=
    reachedChange start reach form h run nz changed
  rw [pos rfl ne] at path
  exact ⟨path,pre,i,rest,eq,mem,nonempty,len,bad⟩

end CertiFFI.Card.Execution.Memory.Lanes
