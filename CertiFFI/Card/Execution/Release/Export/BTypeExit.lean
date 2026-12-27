/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.BTypeExit
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.Breakpoint

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (bTypeTable systemBTypeWrite)
open IsaWitness.Release.Export.SystemCases (systemCensusCandidates)
@[expose] public noncomputable section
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

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes
open IsaWitness.Release.Export.Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults
open IsaWitness.Forms.Impl.Forms.System IsaWitness.Release.Export.FaultOrderProfile

theorem bTypeExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemBTypeWrite) :
    Loc.field .BTypeCompatible ∈ d.witness.effects.writes ∧
      Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have sub : ∀ op ∈ systemBTypeWrite, op ∈ systemCensusCandidates := by decide +kernel
  have hit := sub _ h
  have table := bTypeTable _ hit
  rw [(l1CycleStart357S_toS3HypFullG start).invCanon _ _ d.inInv] at table
  simp only [Option.map_some, Option.some.injEq] at table
  exact ⟨List.contains_iff_mem.mp (table.trans (List.contains_iff_mem.mpr h)),
    candidateExit start reach form hit⟩

end CertiFFI.Card.Execution.Release.Export.Faults
