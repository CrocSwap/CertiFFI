/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.StructureBounds
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.UserObserved
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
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

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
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

omit [SailReal.Laws real] in
theorem observedWord (start : L1CycleStartPremises357S fullInventory inv s c acc) :
    ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w := by
  have H := l1CycleStart357S_toS3HypFullG start
  intro f x dr w reach
  exact word_of_reach H.ready.aarch64 H.hnoReset H.ready.cfg.debugOff
    H.ready.cfg.cycleReady.edesrZero reach

theorem reachedEntry (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t) :
    projRegs t = projRegs s ∨ StructureEntry real inv s t ∧ PriorRead (projRegs s) := by
  have H := l1CycleStart357S_toS3HypFullG start
  have pre : projRegs r = projRegs s :=
    (projRegs_of_execInvP (formGapCtx H reach form).2).trans
      (projRegs_of_reachExec IsaWitness.Export.C2.cfgAtControlLocal
        IsaWitness.Export.S4.s4_fetchInstr H reach)
  obtain ⟨ready, _⟩ := (structureCase start reach form h u).2 run nz
  obtain ⟨post, _, _, esr⟩ := entryEnd_regs finish ready nz
  by_cases eq : projRegs u = projRegs r
  · exact .inl (post.trans (eq.trans pre))
  have ne : Form.svc_aarch64_instrs_system_exceptions_runtime_svc ∉ formsStructureLoads :=
    by decide +kernel
  have hw := nonSvc start reach form (fun he => ne (he ▸ h))
  obtain ⟨fault,ec,prior⟩ := reachedFault start reach form h run nz eq
  rw [pre] at fault prior
  exact .inr ⟨⟨hw, by rw [esr, ec], f,x,dr,w,r,u,d,cs,reach,form,h,
    run,nz,finish,post,fault⟩,prior⟩

theorem preservedScalars (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t) :
    { projRegs s with vlow := (projRegs t).vlow } = projRegs t := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · rw [eq]
  · exact entry.scalar

theorem abortPC (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t) :
    (projRegs t).pc = (projRegs s).pc ∧ elrAt t.regs = s.regs._PC := by
  have scalar := preservedScalars start reach form h run nz finish
  have pc : (projRegs t).pc = (projRegs s).pc := by rw [← scalar]
  have el := (l1CycleStart357S_toS3HypFullG start).ready.el0
  have ht : t.regs.PSTATE.EL ≠ 0#2 := by rw [finish.2.1.elPreserved]; exact nz
  exact ⟨pc, by simpa [projRegs,el,ht] using pc⟩

end CertiFFI.Card.Execution.Memory.Lanes
