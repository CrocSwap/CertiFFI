/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSimdStructL5AP5
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld1LanePort
public import CertiFFI.Card.Execution.Memory.Lanes.LdMultPort

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureEntrySummary` — unified Release bundles for `Ld1..Ld4` -/

open IsaWitness
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User.Lanes OSWitness.Deploy.Execution.Proof.Lanes

namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false

/-- Unified Release summary for `Ld2Lane`: `encode_inj` + `encode_mask` + `clearTop` +
`schedule`. -/
theorem ld2Lane_release_bundle :
    Function.Injective Forms.SimdStructure.Ld2Lane.encode ∧
    (∀ x, Forms.SimdStructure.Ld2Lane.encode x &&& Forms.SimdStructure.Ld2Lane.form.mask =
      Forms.SimdStructure.Ld2Lane.form.value) ∧
    (∀ x, (Forms.SimdStructure.Ld2Lane.encode x).getLsbD 31 = false) ∧
    (∀ x, structureTargets (Forms.SimdStructure.Ld2Lane.encode x) =
      laneTargets 2 (targetReg x.rt)) :=
  ⟨ld2Lane_encode_inj, ld2Lane_encode_mask, ld2Lane_clearTop, ld2Lane_schedule⟩

/-- Unified Release summary for `Ld3Lane`: `encode_inj` + `encode_mask` + `clearTop` +
`schedule`. -/
theorem ld3Lane_release_bundle :
    Function.Injective Forms.SimdStructure.Ld3Lane.encode ∧
    (∀ x, Forms.SimdStructure.Ld3Lane.encode x &&& Forms.SimdStructure.Ld3Lane.form.mask =
      Forms.SimdStructure.Ld3Lane.form.value) ∧
    (∀ x, (Forms.SimdStructure.Ld3Lane.encode x).getLsbD 31 = false) ∧
    (∀ x, structureTargets (Forms.SimdStructure.Ld3Lane.encode x) =
      laneTargets 3 (targetReg x.rt)) :=
  ⟨ld3Lane_encode_inj, ld3Lane_encode_mask, ld3Lane_clearTop, ld3Lane_schedule⟩

/-- Unified Release summary for `Ld4Lane`: `encode_inj` + `encode_mask` + `clearTop` +
`schedule`. -/
theorem ld4Lane_release_bundle :
    Function.Injective Forms.SimdStructure.Ld4Lane.encode ∧
    (∀ x, Forms.SimdStructure.Ld4Lane.encode x &&& Forms.SimdStructure.Ld4Lane.form.mask =
      Forms.SimdStructure.Ld4Lane.form.value) ∧
    (∀ x, (Forms.SimdStructure.Ld4Lane.encode x).getLsbD 31 = false) ∧
    (∀ x, structureTargets (Forms.SimdStructure.Ld4Lane.encode x) =
      laneTargets 4 (targetReg x.rt)) :=
  ⟨ld4Lane_encode_inj, ld4Lane_encode_mask, ld4Lane_clearTop, ld4Lane_schedule⟩

/-- Unified Release summary for `Ld1LanePost`: `encode_inj` + `encode_mask` + `clearTop` +
`schedule`. -/
theorem ld1LanePost_release_bundle :
    Function.Injective Forms.SimdStructure.Ld1LanePost.encode ∧
    (∀ x, Forms.SimdStructure.Ld1LanePost.encode x &&&
      Forms.SimdStructure.Ld1LanePost.form.mask = Forms.SimdStructure.Ld1LanePost.form.value) ∧
    (∀ x, (Forms.SimdStructure.Ld1LanePost.encode x).getLsbD 31 = false) ∧
    (∀ x, structureTargets (Forms.SimdStructure.Ld1LanePost.encode x) =
      laneTargets 1 (targetReg x.rt)) :=
  ⟨ld1LanePost_encode_inj, ld1LanePost_encode_mask, ld1LanePost_clearTop, ld1LanePost_schedule⟩

end CertiFFI.Card.Execution.Memory.Lanes
