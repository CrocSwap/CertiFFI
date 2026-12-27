/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld1LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld2LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld3LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld4LanePort
public import CertiFFI.Card.Execution.Memory.Lanes.LdMultPort

/-!
# [X] User Lane L5A PR4 (`M3`) exports (D1120)

Exports all 24 real `Forms.SimdStructure` load form ports (`Ld1..Ld4` ×
`{Lane, LanePost, Replicate, ReplicatePost, Mult, MultPost}`): `encode_mask/inj/onto`,
`clearTop`, `schedule`, `structureEntry_*`, and `cycle_*_ec24_form`.
-/

open IsaWitness.Release.Export.Memory.Lanes (structureEntry_ld1Mult_form structureEntry_ld2Mult_form structureEntry_ld3Mult_form structureEntry_ld4Mult_form)
open IsaWitness
namespace CertiFFI.Card.Execution.Release.Export.SimdStructL5AP4
open IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false

public section
export IsaWitness.Release.Instruction.Lanes (
  ld1Lane_encode_mask
  ld1Lane_encode_inj
  ld1Lane_schedule
  structureEntry_ld1Lane
  ld1LanePost_encode_mask
  ld1LanePost_encode_inj
  ld1LanePost_schedule
  structureEntry_ld1LanePost
  cycle_ld1LanePost_ec24_form
  ld2Lane_encode_mask
  ld2Lane_encode_inj
  ld2Lane_encode_onto
  ld2Lane_clearTop
  ld2Lane_schedule
  structureEntry_ld2Lane
  cycle_ld2Lane_ec24_form
  ld2LanePost_encode_inj
  ld2Replicate_encode_inj
  ld2ReplicatePost_encode_inj
  ld3Lane_encode_mask
  ld3Lane_encode_inj
  ld3Lane_encode_onto
  ld3Lane_clearTop
  ld3Lane_schedule
  structureEntry_ld3Lane
  cycle_ld3Lane_ec24_form
  ld3LanePost_encode_inj
  ld3Replicate_encode_inj
  ld3ReplicatePost_encode_inj
  ld4Lane_encode_mask
  ld4Lane_encode_inj
  ld4Lane_encode_onto
  ld4Lane_clearTop
  ld4Lane_schedule
  structureEntry_ld4Lane
  cycle_ld4Lane_ec24_form
  ld4LanePost_encode_inj
  ld4Replicate_encode_inj
  ld4ReplicatePost_encode_inj
)
export CertiFFI.Card.Execution.Memory.Lanes (ld1Mult_encode_inj ld1MultPost_encode_inj ld2Mult_encode_inj ld2MultPost_encode_inj ld3Mult_encode_inj ld3MultPost_encode_inj ld4Mult_encode_inj ld4MultPost_encode_inj)
export IsaWitness.Release.Export.Memory.Lanes (structureEntry_ld1Mult_form structureEntry_ld2Mult_form structureEntry_ld3Mult_form structureEntry_ld4Mult_form)
end

end CertiFFI.Card.Execution.Release.Export.SimdStructL5AP4
