/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.PremisesApi
public import IsaWitness.Release.Export.SupervisorCase
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.Memory.Lanes.Supervisor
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
open IsaWitness.Release.Export.Faults (CaseExit)
open IsaWitness.Release.Export.SystemCases (systemSupervisor)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User OSWitness.Deploy.Execution.Proof
open IsaWitness.Release.Export.Faults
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

open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User.Entry IsaWitness.Release.Export.Proof.Entry
open IsaWitness.Release.Export.Host IsaWitness.Release.Export.SystemCases
open IsaWitness.Forms.Impl
namespace Supervisor

end Supervisor

open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem supervisorCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemSupervisor) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have obs := word_of_reach H.ready.aarch64 H.hnoReset H.ready.cfg.debugOff
    H.ready.cfg.cycleReady.edesrZero reach
  have hm : matchesForm d.form w = true := by
    rcases form.2.2 with ⟨hd,_⟩ | ⟨_,_,_,_,_,_,_,_,hd,_⟩
    · have cl := classify_form hd
      unfold classifyForm at cl
      have yes := List.find?_some cl
      exact yes
    · have cl := classifyAbove_form hd
      unfold classifyFormAbove at cl
      have yes := List.find?_some cl
      simp only [Bool.and_eq_true] at yes
      exact yes.2
  have svc : IsSvcWord w = true := by
    rw [List.mem_singleton.mp h] at hm
    simp only [matchesForm,Bool.and_eq_true] at hm
    exact hm.1
  have hw : Boundary.cycleSvcWord s ≠ none := by
    simp [Boundary.cycleSvcWord,obs,svc]
  have init := (formGapCtx H reach form).2
  obtain ⟨t,run,ep,post⟩ := IsaWitness.Release.Export.Memory.Lanes.Supervisor.canonical (real := real) init.1.1.1 h
    (H.invCanon _ _ d.inInv) cs form.1 d.fields
  intro u
  rw [run]
  constructor
  · intro e he hk; cases he; contradiction
  · intro he _; cases he
    refine ⟨ep, ?_⟩
    rcases post with eq | ⟨ec,pc⟩
    · exact .inl eq
    exact .inr (.inl ⟨hw,ec,pc⟩)

end CertiFFI.Card.Execution.Memory.Lanes
