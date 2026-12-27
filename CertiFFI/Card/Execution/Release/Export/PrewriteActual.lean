/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.PrewriteActual
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.FullCensus
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (directEntry exit_of_faultCase memoryKinds nonDirectMemoryCalls orderedExit prewriteForms)
open IsaWitness.Release.Export.Faults (FaultOrder nonDirect)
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
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults

/-- The structural prewrite test only checks the program and its declared call kinds.
Both terminal and returning calls are handled by the concrete Sail suppliers. -/
theorem prewriteExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (order : FaultOrder (cs.prog real d.fields))
    (kinds : ∀ k ∈ nonDirect d.witness.effects.calls, k ∈ memoryKinds) :
    Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have args := scope357 (real := real) start f x r dr w d cs reach form
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, order.2 _, ErrorOrder.quiet order.1 safe,
      nonDirectMemoryCalls H reach form kinds⟩)

theorem prewrite_trap_actual (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (checked : d.form ∈ prewriteForms)
    (trap : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : CycleEpilogueReady t ∧ projRegs t = projRegs r := by
  simp only [prewriteForms, List.mem_append] at checked
  rcases checked with ((st | ord) | sys) | mem
  · exact (checkedPrewrite start reach form st t).2 trap nz
  · exact (orderedExit (l1CycleStart357S_toS3HypFullG start) reach form
      (scope357 (real := real) start f x r dr w d cs reach form) ord t).2 trap nz
  · exact (systemStaticExit start reach form sys t).2 trap nz
  · exact (memoryExit start reach form mem t).2 trap nz

end CertiFFI.Card.Execution.Release.Export.Faults
