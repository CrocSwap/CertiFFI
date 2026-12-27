/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.StructureExact
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.StructureCase
public import IsaWitness.Release.Export.Memory.Lanes.StoreTable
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
open IsaWitness.Release.Export.Faults (directEntry exit_of_faultCase nonDirectMemoryCalls)
open IsaWitness.Release.Export.Memory.Lanes (formsStructureLane formsStructureStores oneLength oneLoadForms structureStoreKinds)
open IsaWitness.Release.Export.Faults (nonDirect)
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

open IsaWitness.Forms.Impl.Forms

theorem structureStoreExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ IsaWitness.Release.Export.Memory.Lanes.StoreOrder.stores) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have canon := H.invCanon _ _ d.inInv
  have ks := structureStoreKinds _ h
  rw [canon] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have args := scope357 (real := real) start f x r dr w d cs reach form
  obtain ⟨order, arg⟩ := IsaWitness.Release.Export.Memory.Lanes.StoreOrder.checked h _ canon cs form.1 real d.fields
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, arg _, ErrorOrder.quiet order safe,
      nonDirectMemoryCalls H reach form ks⟩)

theorem storesExact (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ IsaWitness.Release.Export.Memory.Lanes.formsStructureStores) : Syndrome.ExactFormExit (cs.prog real d.fields) x r :=
  structureStoreExit start reach form (List.mem_append_right _ h)

theorem laneExact (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLane) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have split : ∀ op ∈ formsStructureLane, op ∈ oneLoadForms ∨ op ∈ IsaWitness.Release.Export.Memory.Lanes.StoreOrder.stores :=
    by decide +kernel
  rcases split _ h with ld | st
  · have inc : ∀ op ∈ oneLoadForms, op ∈ formsStructureLoads := by decide +kernel
    have load := inc _ ld
    have canon := (l1CycleStart357S_toS3HypFullG start).invCanon _ _ d.inInv
    have len := oneLength ld _ canon d.fields
    have enc : d.witness.spec.encode d.fields = w := by
      rcases form.2.2 with ⟨hd, _⟩ | ⟨_, _, _, _, _, _, _, _, hd, _⟩
      · exact IsaWitness.Export.S7.classifySound inv w d hd
      · exact classifyAbove_sound inv _ w d hd
    rw [enc] at len
    intro u
    refine ⟨(structureCase start reach form load u).1, fun run nz => ?_⟩
    rcases structureRun start reach form load run with reg | ⟨_,fault,_⟩
    · exact (show TakenRegs r u from reg) nz
    obtain ⟨pre,i,rest,eq,agree,ep,_⟩ := fault
    rw [eq, List.length_append, List.length_cons] at len
    have nil : pre = [] := List.length_eq_zero_iff.mp (by omega)
    subst pre
    exact ⟨ep,agree.nil_eq⟩
  exact structureStoreExit start reach form st

end CertiFFI.Card.Execution.Memory.Lanes
