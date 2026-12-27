/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Faults.St1LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Faults.St2LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Faults.St3LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Faults.St4LanePort
public import CertiFFI.Card.Execution.Memory.Faults.StMultPort

open IsaWitness.Release.Export.Memory.Faults (st1Mult_bit24_false st2Mult_bit24_false st3Mult_bit24_false st4Mult_bit24_false)
@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `StructureStoreSummary` — unified Release bundles for `St1..St4` -/

open IsaWitness
open IsaWitness.Release.Instruction.Faults
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User.Lanes OSWitness.Deploy.Execution.Proof.Lanes

namespace CertiFFI.Card.Execution.Memory.Faults
set_option autoImplicit false

theorem st1Lane_release_bundle :
    Function.Injective Forms.SimdStructure.St1Lane.encode ∧
    (∀ x, Forms.SimdStructure.St1Lane.encode x &&& Forms.SimdStructure.St1Lane.form.mask =
      Forms.SimdStructure.St1Lane.form.value) ∧
    (∀ x, (Forms.SimdStructure.St1Lane.encode x).getLsbD 31 = false) ∧
    (∀ x, (Forms.SimdStructure.St1Lane.encode x).getLsbD 22 = false) ∧
    (∀ x, structureTargets (Forms.SimdStructure.St1Lane.encode x) =
      laneTargets 1 (targetReg x.rt)) :=
  ⟨st1Lane_encode_inj, st1Lane_encode_mask, st1Lane_clearTop, st1Lane_loadBit, st1Lane_schedule⟩

theorem st1LanePost_release_bundle :
    Function.Injective Forms.SimdStructure.St1LanePost.encode ∧
    (∀ x, Forms.SimdStructure.St1LanePost.encode x &&&
      Forms.SimdStructure.St1LanePost.form.mask = Forms.SimdStructure.St1LanePost.form.value) ∧
    (∀ x, (Forms.SimdStructure.St1LanePost.encode x).getLsbD 31 = false) ∧
    (∀ x, (Forms.SimdStructure.St1LanePost.encode x).getLsbD 22 = false) ∧
    (∀ x, structureTargets (Forms.SimdStructure.St1LanePost.encode x) =
      laneTargets 1 (targetReg x.rt)) :=
  ⟨st1LanePost_encode_inj, st1LanePost_encode_mask, st1LanePost_clearTop,
    st1LanePost_loadBit, st1LanePost_schedule⟩

theorem st2Lane_release_bundle :
    Function.Injective Forms.SimdStructure.St2Lane.encode ∧
    (∀ x, Forms.SimdStructure.St2Lane.encode x &&& Forms.SimdStructure.St2Lane.form.mask =
      Forms.SimdStructure.St2Lane.form.value) ∧
    (∀ x, (Forms.SimdStructure.St2Lane.encode x).getLsbD 31 = false) ∧
    (∀ x, (Forms.SimdStructure.St2Lane.encode x).getLsbD 22 = false) ∧
    (∀ x, structureTargets (Forms.SimdStructure.St2Lane.encode x) =
      laneTargets 2 (targetReg x.rt)) :=
  ⟨st2Lane_encode_inj, st2Lane_encode_mask, st2Lane_clearTop, st2Lane_loadBit, st2Lane_schedule⟩

theorem st3Lane_release_bundle :
    Function.Injective Forms.SimdStructure.St3Lane.encode ∧
    (∀ x, Forms.SimdStructure.St3Lane.encode x &&& Forms.SimdStructure.St3Lane.form.mask =
      Forms.SimdStructure.St3Lane.form.value) ∧
    (∀ x, (Forms.SimdStructure.St3Lane.encode x).getLsbD 31 = false) ∧
    (∀ x, (Forms.SimdStructure.St3Lane.encode x).getLsbD 22 = false) ∧
    (∀ x, structureTargets (Forms.SimdStructure.St3Lane.encode x) =
      laneTargets 3 (targetReg x.rt)) :=
  ⟨st3Lane_encode_inj, st3Lane_encode_mask, st3Lane_clearTop, st3Lane_loadBit, st3Lane_schedule⟩

theorem st4Lane_release_bundle :
    Function.Injective Forms.SimdStructure.St4Lane.encode ∧
    (∀ x, Forms.SimdStructure.St4Lane.encode x &&& Forms.SimdStructure.St4Lane.form.mask =
      Forms.SimdStructure.St4Lane.form.value) ∧
    (∀ x, (Forms.SimdStructure.St4Lane.encode x).getLsbD 31 = false) ∧
    (∀ x, (Forms.SimdStructure.St4Lane.encode x).getLsbD 22 = false) ∧
    (∀ x, structureTargets (Forms.SimdStructure.St4Lane.encode x) =
      laneTargets 4 (targetReg x.rt)) :=
  ⟨st4Lane_encode_inj, st4Lane_encode_mask, st4Lane_clearTop, st4Lane_loadBit, st4Lane_schedule⟩

theorem st1Mult_release_bundle :
    Function.Injective Forms.SimdStructure.St1.encode ∧
    (∀ x, Forms.SimdStructure.St1.encode x &&& Forms.SimdStructure.St1.form.mask =
      Forms.SimdStructure.St1.form.value) ∧
    (∀ x, (Forms.SimdStructure.St1.encode x).getLsbD 24 = false) ∧
    (∀ x, (Forms.SimdStructure.St1.encode x).getLsbD 22 = false) :=
  ⟨st1Mult_encode_inj, st1Mult_encode_mask, st1Mult_bit24_false, st1Mult_loadBit⟩

theorem st2Mult_release_bundle :
    Function.Injective Forms.SimdStructure.St2.encode ∧
    (∀ x, Forms.SimdStructure.St2.encode x &&& Forms.SimdStructure.St2.form.mask =
      Forms.SimdStructure.St2.form.value) ∧
    (∀ x, (Forms.SimdStructure.St2.encode x).getLsbD 24 = false) ∧
    (∀ x, (Forms.SimdStructure.St2.encode x).getLsbD 22 = false) :=
  ⟨st2Mult_encode_inj, st2Mult_encode_mask, st2Mult_bit24_false, st2Mult_loadBit⟩

theorem st3Mult_release_bundle :
    Function.Injective Forms.SimdStructure.St3.encode ∧
    (∀ x, Forms.SimdStructure.St3.encode x &&& Forms.SimdStructure.St3.form.mask =
      Forms.SimdStructure.St3.form.value) ∧
    (∀ x, (Forms.SimdStructure.St3.encode x).getLsbD 24 = false) ∧
    (∀ x, (Forms.SimdStructure.St3.encode x).getLsbD 22 = false) :=
  ⟨st3Mult_encode_inj, st3Mult_encode_mask, st3Mult_bit24_false, st3Mult_loadBit⟩

theorem st4Mult_release_bundle :
    Function.Injective Forms.SimdStructure.St4.encode ∧
    (∀ x, Forms.SimdStructure.St4.encode x &&& Forms.SimdStructure.St4.form.mask =
      Forms.SimdStructure.St4.form.value) ∧
    (∀ x, (Forms.SimdStructure.St4.encode x).getLsbD 24 = false) ∧
    (∀ x, (Forms.SimdStructure.St4.encode x).getLsbD 22 = false) :=
  ⟨st4Mult_encode_inj, st4Mult_encode_mask, st4Mult_bit24_false, st4Mult_loadBit⟩

end CertiFFI.Card.Execution.Memory.Faults
