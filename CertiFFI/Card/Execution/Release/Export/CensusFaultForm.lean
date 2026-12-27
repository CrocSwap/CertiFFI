/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.CensusErrorCalls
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
open IsaWitness.Release.Export.Faults (directEntry exit_of_faultCase)
open IsaWitness.Release.Export.Faults (ErrorCallQ FaultCase FaultOrder)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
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
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FaultOrderProfile

theorem loadErrorCalls_of_gapCtx {W : Footprint} {r : State} (ctx : GapCtx fullInventory W r)
    (term : ∀ {α : Type}, Call α → Prop) : ErrorCalls @ErrorCallQ W [.read, .readP] r @term := by
  obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := ctx.reach
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have back := (facts.reachExec_execInv H reach).2.1
  have mem := facts.memPremises_reachExec H reach H.memCfg
  intro α a u hk
  rcases List.mem_cons.mp hk with one | pair
  · exact IsaWitness.Release.Export.ReadCalls.readErrorCalls back mem _ a u (List.mem_singleton.mpr one)
  exact IsaWitness.Release.Export.ReadCalls.readPairErrorCalls back mem _ a u pair

def CensusFaultForm {g : Form} (wit : FormWitness g) : Prop :=
  (∀ k ∈ wit.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
    .timedWait, .callSupervisor, .checkSupervisorTrap]) ∧
  ∀ cs ∈ wit.spec.cases, ∀ (R : Type) [SailReal R] y, FaultOrder (cs.prog R y)

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem CensusFaultForm.at_case (h : CensusFaultForm d.witness)
    (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs) :
    FaultCase real x r d cs := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have order := h.2 cs form.1 real d.fields
  exact ⟨(formGapCtx H reach form).2, order.2 _, ErrorOrder.quiet order.1 safe,
    censusErrorCalls_nonDirect H reach form h.1⟩

theorem CensusFaultForm.exit (h : CensusFaultForm d.witness)
    (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs) :
    Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have args := scope357 (real := real) start f x r dr w d cs reach form
  exact exit_of_faultCase H directEntry reach form args (.inr (h.at_case H reach form))

end CertiFFI.Card.Execution.Release.Export.Faults
