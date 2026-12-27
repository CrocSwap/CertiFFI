/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.StructurePrefix
public import CertiFFI.Card.Execution.Release.Export.VectorCycle
import CertiFFI.Card.Execution.Release.Export.WordScope357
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
open IsaWitness.Release.Export.Faults (CaseExit DirectQ directEntry directErrorCall errorCalls_direct)
open IsaWitness.Release.Export.Memory.Lanes (Stopped Traced)
open IsaWitness.Release.Export.Faults (ErrorCallQ simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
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

theorem structureTrace (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {e : exception} {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User e) u) :
    (if IsExceptionTaken e then TakenRegs r u else projRegs u = projRegs r) ∨
      Traced (structureTargets w) false (projRegs r) (.User e) u (cs.prog real d.fields) r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have cen := facts.census_enc_v2 inv s c acc H _ _ d.inInv
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have frames := facts.framesOk_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have sets := cen.1.1 real cs form.1 d.fields
  have init := (formGapCtx H reach form).2
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args (cen.2.2.2.1 real cs form.1 d.fields)
  have back := (facts.reachExec_execInv H reach).2.1
  have mem := facts.memPremises_reachExec H reach H.memCfg
  let W := censusWritesFp d.witness
  have ok : ErrorCalls @DirectQ W (.takeException :: simpleKinds) x @PartTakenTerm :=
    errorCalls_direct (directErrorCall directEntry W x)
      (IsaWitness.Release.Export.Primitive.simpleCalls W x)
  have enc : d.witness.spec.encode d.fields = w := by
    rcases form.2.2 with ⟨hd, _⟩ | ⟨_, _, _, _, _, _, _, _, hd, _⟩
    · exact IsaWitness.Export.S7.classifySound inv w d hd
    · exact classifyAbove_sound inv _ w d hd
  have res := IsaWitness.Release.Export.Memory.Lanes.Prefix.allChecked h _ (H.invCanon _ _ d.inInv) cs form.1 real d.fields
    back mem cen.1.2.2.2.1 ok sets frames safe _ scope r trivial init e u run
  rw [enc] at res
  simpa only [TakenRegs, projRegs_of_execInvP init] using res

theorem structureRun (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {e : exception} {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User e) u) :
    (if IsExceptionTaken e then TakenRegs r u else projRegs u = projRegs r) ∨
      Stopped (structureTargets w) false (projRegs r) (.User e) u := by
  exact (structureTrace start reach form h run).imp_right And.left

theorem structureCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  intro u
  constructor
  · intro e run hk _
    rcases structureRun start reach form h run with reg | stop
    · have no : IsExceptionTaken e = false := by
        cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
      simpa only [no, Bool.false_eq_true, ite_false] using reg
    · cases stop.1
      contradiction
  · intro run hel
    rcases structureRun start reach form h run with reg | ⟨_, fault, ec, _⟩
    · have pre : TakenRegs r u := reg
      exact ⟨(pre hel).1, .inl (pre hel).2⟩
    have ne : Form.svc_aarch64_instrs_system_exceptions_runtime_svc ∉ formsStructureLoads :=
      by decide +kernel
    have hw := nonSvc start reach form (fun he => ne (he ▸ h))
    have ep : CycleEpilogueReady u := by
      obtain ⟨_, _, _, _, _, ep, _⟩ := fault
      exact ep
    exact ⟨ep, .inr (.inr (.inr ⟨hw,h,ec,fault⟩))⟩

end CertiFFI.Card.Execution.Memory.Lanes
