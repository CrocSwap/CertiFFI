/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Faults.St1LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Faults.St2LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Faults.St3LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Faults.St4LanePort
public import CertiFFI.Card.Execution.Memory.Faults.StMultPort

/-!
# [X] User Lane L5B PR2 (`M3`) Release exports (D1124)

Exports all 16 real `Forms.SimdStructure` store form ports (`St1..St4` ×
`{Lane, LanePost, Mult, MultPost}`): `encode_mask/inj/onto`, `clearTop`,
`loadBit`, `schedule`, `structureEntry_*`, and `cycle_*_ec24_form`.
-/

open IsaWitness.Release.Export.Memory.Faults (structureEntry_st1Mult_form structureEntry_st2Mult_form structureEntry_st3Mult_form structureEntry_st4Mult_form)
open IsaWitness
namespace CertiFFI.Card.Execution.Release.Export.SimdStructL5BP2
open IsaWitness.Release.Instruction.Faults CertiFFI.Card.Execution.Memory.Faults
set_option autoImplicit false

public section
export IsaWitness.Release.Instruction.Faults (
  st1Lane_encode_mask
  st1Lane_encode_inj
  st1Lane_encode_onto
  st1Lane_clearTop
  st1Lane_loadBit
  st1Lane_schedule
  structureEntry_st1Lane
  cycle_st1Lane_ec24_form
  st1LanePost_encode_mask
  st1LanePost_encode_inj
  st1LanePost_loadBit
  st1LanePost_schedule
  structureEntry_st1LanePost
  cycle_st1LanePost_ec24_form
  st2Lane_encode_mask
  st2Lane_encode_inj
  st2Lane_encode_onto
  st2Lane_clearTop
  st2Lane_loadBit
  st2Lane_schedule
  structureEntry_st2Lane
  cycle_st2Lane_ec24_form
  st2LanePost_encode_inj
  st2LanePost_loadBit
  structureEntry_st2LanePost
  st3Lane_encode_mask
  st3Lane_encode_inj
  st3Lane_encode_onto
  st3Lane_clearTop
  st3Lane_loadBit
  st3Lane_schedule
  structureEntry_st3Lane
  cycle_st3Lane_ec24_form
  st3LanePost_encode_inj
  st3LanePost_loadBit
  structureEntry_st3LanePost
  st4Lane_encode_mask
  st4Lane_encode_inj
  st4Lane_encode_onto
  st4Lane_clearTop
  st4Lane_loadBit
  st4Lane_schedule
  structureEntry_st4Lane
  cycle_st4Lane_ec24_form
  st4LanePost_encode_inj
  st4LanePost_loadBit
  structureEntry_st4LanePost
)
export CertiFFI.Card.Execution.Memory.Faults (st1Mult_encode_inj st1Mult_loadBit st1MultPost_encode_inj st2Mult_encode_inj st2Mult_loadBit st2MultPost_encode_inj st3Mult_encode_inj st3Mult_loadBit st3MultPost_encode_inj st4Mult_encode_inj st4Mult_loadBit st4MultPost_encode_inj)
export IsaWitness.Release.Export.Memory.Faults (structureEntry_st1Mult_form structureEntry_st2Mult_form structureEntry_st3Mult_form structureEntry_st4Mult_form)
end

end CertiFFI.Card.Execution.Release.Export.SimdStructL5BP2
