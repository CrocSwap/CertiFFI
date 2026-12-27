/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.UndefEntry
public import CertiFFI.Card.Execution.Memory.Lanes.SupervisorDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.StructureCase
public import CertiFFI.Card.Execution.Release.Export.SystemTable
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.UserObserved
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.SvcCycleSyndrome
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (availableEL2)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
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

open IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts



open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry
open CertiFFI.Card.Execution.Release.Export.Host CertiFFI.Card.Execution.Release.Export.SystemCases
open IsaWitness.Forms.Impl
namespace Supervisor

theorem call (imm : BitVec 16) (s : State) (ready : CycleExecReady s)
    (frame : ExecFrame s.regs) :
    ∃ t, AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      Result s t := by
  obtain ⟨t, run, _, ep, _⟩ := hostCall imm s ready frame
  have pc := (CertiFFI.Card.Execution.Release.Export.Entry.svcQuietRegs ready frame run).2.2.2
  refine ⟨t, run, ep, .inr ⟨?_,pc⟩⟩
  obtain ⟨next, entry, ⟨rec, kind, _, step⟩, same, routed⟩ :=
    Decode.svc_handoff_with_record imm s ready.1.user
      (StepInt.thisInstrA64_iff.mpr frame.2) ready.2 ready.1.off.mdscr.1
  have ctx := Decode.branchTargetEntry_ctx s entry same ready.1.user ready.1.off
    ready.2.1 frame.1.2.1
  have quiet := Decode.catchQuiet_of_off s entry ready.1.off same
  rw [routed, step] at run
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have obs := ((IsaWitness.Std.Exception.Iesb.takeException_observed el rec _ _ entry ctx quiet).2
      _ _ run).2
  have ht : t.regs.PSTATE.EL = el := by
    obtain ⟨_, _, _, _, _, ps, _⟩ := id obs
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  have lvl : el = EL1 ∨ el = EL2 := by
    unfold el
    rw [IsaWitness.Std.Exception.undefTarget_eq]
    split
    · exact .inr rfl
    · exact .inl rfl
  have outcome : ExceptionOutcome .svc entry t :=
    ⟨el, rec, _, 0, lvl, by rw [kind]; rfl, ht, obs, fun h => by rw [kind] at h; cases h⟩
  have hU : IsaWitness.ModelIface.Step.S3Undef.Facts := inferInstance
  have h := hU.see_same_ready same.1 same.2.1 same.2.2.1 same.2.2.2 ready
  exact (svc_cycle_syndrome h.1.user (same.1 ▸ frame.2) outcome ep).1

theorem body (y : Forms.System.Svc.Fields) (s : State) (ready : CycleExecReady s)
    (frame : ExecFrame s.regs) :
    ∃ t, (Forms.System.Svc.program.prog y).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      Result s t := by
  obtain ⟨next, v, out, same, check⟩ := Decode.svcTrap_handoff y.imm16 s ready.1.user
  have hU : IsaWitness.ModelIface.Step.S3Undef.Facts := inferInstance
  have hv := hU.see_same_ready same.1 same.2.1 same.2.2.1 same.2.2.2 ready
  have fv : ExecFrame v.regs := same.1 ▸ frame
  have eq : projRegs v = projRegs s := by unfold projRegs; rw [same.1]
  change ∃ t, (AArch64_CheckForSVCTrap y.imm16 >>= fun _ =>
    AArch64_CallSupervisor y.imm16 >>= fun _ => pure ()) s = _ ∧ _
  rw [Decode.trapOutcome_iff] at out
  rcases out with rfl | ⟨enabled,rec,kind,pa,rfl⟩
  · obtain ⟨t, run, post⟩ := call y.imm16 v hv fv
    refine ⟨t, ?_, by unfold Result at *; rw [eq] at post; exact post⟩
    simp only [bind, EStateM.bind, check, pure, EStateM.pure, run]
  · have en : IsaWitness.Std.SimdAccess.el2At v.regs = true := by
      rw [same.1]
      have user := ready.1.user
      have h1 := IsaWitness.Std.Mem.el2_run s.regs user.noAArch32Above user.aa64el0 s rfl
      have h2 := IsaWitness.Std.Regime.el2Enabled_run s
      rw [h1] at h2
      exact (EStateM.Result.ok.inj h2).1.trans enabled
    obtain ⟨t, run, ep, proj⟩ := entryAt v EL2 rec hv fv
      ⟨.inr (.inl rfl),availableEL2 en,fun _ => en,
        .inl (.inl (by rw [kind]; simp [EntryReportKind])),pa⟩
    refine ⟨t, ?_, ep, .inl (proj.trans eq)⟩
    rw [same.1] at run
    simp only [bind, EStateM.bind, check, run]

end Supervisor
end CertiFFI.Card.Execution.Memory.Lanes
